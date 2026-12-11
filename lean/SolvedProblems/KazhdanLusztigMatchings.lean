module
public import SolvedProblems.KazhdanLusztigPhase
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Signed perfect matchings and colored minors, §2–3 of the mask formula. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Finset ZMod MvPolynomial
variable {L : ℕ} [NeZero L]

theorem half_turn (even : 2 ∣ L) : stdAddChar (((L / 2 : ℕ) : ZMod L)) = -1 := by
  let x : ZMod L := ↑(L / 2)
  have hn : x ≠ 0 := by
    unfold x
    rw [Ne,natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) even) (by decide))
      (Nat.div_lt_self (NeZero.pos L) (by decide))
  have hs : stdAddChar x ^ 2 = 1 := by
    rw [char_pow, show ((2 : ℕ) : ZMod L) * x = 0 by
      unfold x
      rw [←Nat.cast_mul,Nat.mul_div_cancel' even,ZMod.natCast_self], AddChar.map_zero_eq_one]
  exact (sq_eq_one_iff.mp hs).resolve_left (by
    rw [← (stdAddChar (N := L)).map_zero_eq_one, injective_stdAddChar.eq_iff]
    exact hn)

variable {I C : Type*} [Fintype I] [DecidableEq I]

/-- Both sides of the square are indexed in their chosen orders. The type
of edges at an entry retains distinct parallel edges of identical label. -/
structure Square (I C : Type*) (L : ℕ) where
  Edge : I → I → Type
  [finite : ∀ i j, Fintype (Edge i j)]
  phase : ∀ i j, Edge i j → ZMod L
  color : ∀ i j, Edge i j → Option C

namespace Square
attribute [instance] finite
variable (G : Square I C L)

abbrev Matching := (σ : Equiv.Perm I) × ((i : I) → G.Edge (σ i) i)

def exponent : Option C → C →₀ ℕ
  | none => 0
  | some c => Finsupp.single c 1

def colors (m : G.Matching) : C →₀ ℕ :=
  ∑ i, exponent (G.color (m.1 i) i (m.2 i))

def parityPhase (L : ℕ) (σ : Equiv.Perm I) : ZMod L :=
  if Equiv.Perm.sign σ = 1 then 0 else ↑(L/2)

def total (m : G.Matching) : ZMod L :=
  parityPhase L m.1 + ∑ i, G.phase (m.1 i) i (m.2 i)

def counts (d : C →₀ ℕ) (j : ZMod L) : ℤ := by
  classical
  exact ↑((univ.filter fun m : G.Matching => G.colors m = d).filter fun m => G.total m = j).card

def Unbalanced : Prop := ∃ d j, imbalance (G.counts d) j ≠ 0

def matrix : Matrix I I (MvPolynomial C ℂ) := Matrix.of fun i j =>
  ∑ e : G.Edge i j, monomial (exponent (G.color i j e)) (stdAddChar (G.phase i j e))

omit [Fintype I] in
private theorem monomial_product (s : Finset I) (d : I → C →₀ ℕ) (p : I → ZMod L) :
    ∏ i ∈ s, monomial (d i) (stdAddChar (p i)) =
      monomial (∑ i ∈ s, d i) (stdAddChar (∑ i ∈ s, p i)) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, ih, monomial_mul_monomial, AddChar.map_add_eq_mul]

theorem determinant_expansion (even : 2 ∣ L) :
    G.matrix.det = ∑ m : G.Matching, monomial (G.colors m) (stdAddChar (G.total m)) := by
  rw [Matrix.det_apply', Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => ?_
  have sign : (↑(↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial C ℂ) =
      MvPolynomial.C (stdAddChar (parityPhase L σ)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
      simp [parityPhase,h,half_turn even]
  simp only [matrix, Matrix.of_apply, Fintype.prod_sum, sign, Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [monomial_product, C_mul_monomial, colors,total,AddChar.map_add_eq_mul]

theorem coefficient (even : 2 ∣ L) (d : C →₀ ℕ) :
    G.matrix.det.coeff d = frequency (G.counts d) 1 := by
  classical
  rw [G.determinant_expansion even, coeff_sum]
  simp only [coeff_monomial, ←sum_filter]
  unfold frequency
  rw [← Finset.sum_fiberwise _ G.total]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => stdAddChar j)
    (fun m hm => congrArg _ (mem_filter.mp hm).2)]
  simp [counts, mul_comm]

/-- Lemma 2. The integer matching test in the paper is equivalent to
nonvanishing of the determinant polynomial, for any even phase modulus. -/
theorem unbalanced_iff_det_ne_zero (even : 2 ∣ L) :
    G.Unbalanced ↔ G.matrix.det ≠ 0 := by
  simp only [Unbalanced,phase_filter,Ne,←G.coefficient even]
  rw [MvPolynomial.ext_iff]
  simp

end Square
end KLMasks
