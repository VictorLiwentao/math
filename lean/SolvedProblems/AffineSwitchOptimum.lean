module

public import SolvedProblems.AffineSwitchColumns
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace AffineSwitch
open Finset

variable {V : Type*} [Fintype V]

/-- Total bit cost ranges over arbitrarily many joins of arbitrary positive
widths; every join is additive on the input-output difference at each port. -/
def Feasible (G : SimpleGraph V) (w budget : ℕ) : Prop :=
  ∃ (r : ℕ) (l : Fin r → ℕ), (∀ j, 0 < l j) ∧ (∑ j, l j) ≤ budget ∧
    ∃ H : V → Word (w+1) →+ ((j : Fin r) → Word (l j)), detects G H

omit [Fintype V] in
theorem colorCount (G : SimpleGraph V) (J : Type*) [Fintype J] :
    Nonempty (G.Coloring (Code J)) ↔ G.Colorable (2^(Fintype.card J)-1) := by
  classical
  let e : Code J ≃ Fin (2^(Fintype.card J)-1) := Fintype.equivFinOfCardEq (α := Code J) (by simpa only [Nat.card_eq_fintype_card] using code_card J)
  exact (G.recolorOfEquiv e).nonempty_congr

theorem feasible_iff (G : SimpleGraph V) (w budget : ℕ) :
    Feasible G w budget ↔ ∃ k, (w+1)*k ≤ budget ∧ G.Colorable (2^k-1) := by
  classical
  constructor
  · rintro ⟨r,l,_,bound,H,safe⟩
    let J := {j : Fin r // w+1 ≤ l j}
    refine ⟨Fintype.card J,?_,(colorCount G J).mp (lower G l H safe)⟩
    apply le_trans _ bound
    let A := Finset.univ.filter (fun j => w+1 ≤ l j)
    have card : Fintype.card J = A.card := Fintype.card_subtype _
    rw [card,Nat.mul_comm,← Finset.sum_const_nat (m := w+1) (s := A) (f := fun _ => w+1) (fun _ _ => rfl)]
    calc _ ≤ ∑ j ∈ A, l j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun i => w+1 ≤ l i) from hj)).2)
         _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  · rintro ⟨k,cost,color⟩
    have h := (colorCount G (Fin k)).mpr (by simpa using color)
    obtain ⟨H,safe⟩ := upper G h.some
    exact ⟨k,fun _ => w+1,fun _ => Nat.zero_lt_succ _,by simpa [Nat.mul_comm] using cost,H,safe⟩

theorem palette_exists (G : SimpleGraph V) : ∃ n, G.Colorable n :=
  ⟨_,G.colorable_of_fintype⟩

noncomputable def palette (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (palette_exists G)

/-- For a nonempty finite switch bank of uniform width w+1, this is the
exact attainable budget threshold, with χ defined as the least finite
palette coloring the port conflict graph. -/
theorem uniform_optimum [Nonempty V] (G : SimpleGraph V) (w budget : ℕ) :
    Feasible G w budget ↔ (w+1) * Nat.clog 2 (palette G + 1) ≤ budget := by
  classical
  let n := palette G
  have chr : G.Colorable n := Nat.find_spec (palette_exists G)
  have minimal {k} (c : G.Colorable k) : n ≤ k := Nat.find_min' _ c
  have pos : 0 < 2^(Nat.clog 2 (n+1)) := Nat.pow_pos (by decide)
  rw [feasible_iff]
  constructor
  · rintro ⟨k,cost,h⟩
    have le := minimal h
    have powpos : 0 < 2^k := Nat.pow_pos (by decide)
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (show n+1 ≤ 2^k by omega)
    exact (Nat.mul_le_mul_left (w+1) this).trans cost
  · intro h
    refine ⟨_,h,SimpleGraph.Colorable.mono ?_ chr⟩
    have powbound := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_refl (Nat.clog 2 (n+1)))
    change n ≤ 2^(Nat.clog 2 (n+1))-1
    omega

end AffineSwitch
