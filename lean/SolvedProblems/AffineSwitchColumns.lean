module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace AffineSwitch

abbrev Word (w : ℕ) := ZMod (2^w)

def top (w : ℕ) : Word (w+1) := ((2^w : ℕ) : Word (w+1))

theorem top_ne (w : ℕ) : top w ≠ 0 := by
  intro h
  have p : 0 < 2^w := Nat.pow_pos (by decide)
  have lt : 2^w < 2^(w+1) := by rw [pow_succ]; omega
  have e := congrArg ZMod.val h
  rw [top,ZMod.val_natCast_of_lt lt,ZMod.val_zero] at e
  omega

theorem top_add (w : ℕ) : top w + top w = 0 := by
  change ((2^w : ℕ) : Word (w+1)) + _ = _
  rw [top,← Nat.cast_add,show (2^w : ℕ)+2^w = 2^(w+1) by rw [pow_succ]; omega]
  exact ZMod.natCast_self _

/-- In a word group there is exactly one nonzero element killed by two. -/
theorem double_kernel (l : ℕ) (x y : Word l) (hx : x+x=0) (hy : y+y=0)
    (eq : x=0 ↔ y=0) : x=y := by
  by_cases z : x=0
  · exact z.trans (eq.mp z).symm
  have other : y ≠ 0 := fun e => z (eq.mpr e)
  have mid (v : Word l) (hv : v+v=0) (hn : v ≠ 0) : v.val + v.val = 2^l := by
    have pos : v.val ≠ 0 := (ZMod.val_ne_zero v).mpr hn
    have lt := ZMod.val_lt v
    have e := congrArg ZMod.val hv
    rw [ZMod.val_add,ZMod.val_zero] at e
    by_cases bound : v.val+v.val < 2^l
    · rw [Nat.mod_eq_of_lt bound] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
      omega
  apply ZMod.val_injective
  have := mid x hx z
  have := mid y hy other
  omega

theorem short_zero {w l : ℕ} (f : Word (w+1) →+ Word l) (h : l ≤ w) : f (top w) = 0 := by
  have e : top w = (2^w : ℕ) • (1 : Word (w+1)) := by simp [top,nsmul_eq_mul]
  rw [e,map_nsmul,nsmul_eq_mul]
  suffices ((2^w : ℕ) : Word l) = 0 by simp [this]
  exact (ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow 2 h)

variable {V : Type*}

/-- The additive columns of the discrepancy check. Closing every port except
one, or except an adjacent pair, must detect every nonzero discrepancy. -/
def detects {B A : Type*} [AddCommGroup A] [AddCommGroup B] (G : SimpleGraph V)
    (H : V → A →+ B) : Prop :=
  (∀ i x, H i x = 0 → x=0) ∧
  ∀ ⦃i j⦄, G.Adj i j → ∀ x y, H i x + H j y = 0 → x=0 ∧ y=0

abbrev Code (J : Type*) := {c : J → Bool // c ≠ fun _ => false}

theorem code_card (J : Type*) [Fintype J] : Nat.card (Code J) = 2^(Fintype.card J)-1 := by
  classical
  dsimp [Code]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simp

theorem lower {w r : ℕ} (G : SimpleGraph V) (l : Fin r → ℕ)
    (H : V → Word (w+1) →+ ((j : Fin r) → Word (l j))) (safe : detects G H) :
    Nonempty (G.Coloring (Code {j : Fin r // w+1 ≤ l j})) := by
  classical
  let t i := H i (top w)
  have double i j : t i j + t i j = 0 := by
    change (H i (top w) + H i (top w)) j = 0
    rw [← map_add,top_add,map_zero]
    rfl
  have short i j (h : l j ≤ w) : t i j = 0 := by
    let f : Word (w+1) →+ Word (l j) := (Pi.evalAddMonoidHom _ j).comp (H i)
    exact short_zero f h
  let bit i (j : {j : Fin r // w+1 ≤ l j}) := decide (t i j.val ≠ 0)
  have nonzero i : bit i ≠ fun _ => false := by
    intro h
    apply top_ne w (safe.1 i (top w) ?_)
    funext j
    by_cases long : w+1 ≤ l j
    · simpa [bit] using congrFun h ⟨j,long⟩
    · exact short i j (by omega)
  refine ⟨SimpleGraph.Coloring.mk (fun i => ⟨bit i,nonzero i⟩) (fun {i j} adj eq => ?_)⟩
  have same : t i = t j := by
    funext k
    by_cases long : w+1 ≤ l k
    · apply double_kernel _ _ _ (double i k) (double j k)
      have e := congrFun (congrArg Subtype.val eq) ⟨k,long⟩
      simpa [bit] using e
    · exact (short i k (by omega)).trans (short j k (by omega)).symm
  apply top_ne w
  apply (safe.2 adj (top w) (-(top w)) ?_).1
  rw [map_neg,← sub_eq_add_neg,sub_eq_zero]
  exact same

theorem upper {w k : ℕ} (G : SimpleGraph V) (c : G.Coloring (Code (Fin k))) :
    ∃ H : V → Word (w+1) →+ (Fin k → Word (w+1)), detects G H := by
  classical
  let H (i : V) : Word (w+1) →+ (Fin k → Word (w+1)) :=
    { toFun := fun x j => if (c i).val j then x else 0
      map_zero' := by ext j; simp
      map_add' := by intro x y; ext j; cases v : (c i).val j <;> simp [v] }
  have present (i : V) : ∃ j, (c i).val j = true := by
    by_contra! h
    exact (c i).property (funext (by simpa using h))
  have single i x (e : H i x = 0) : x = 0 := by
    obtain ⟨j,hj⟩ := present i
    simpa [H,hj] using congrFun e j
  refine ⟨H,single,fun {i j} adj x y e => ?_⟩
  have diff : ∃ n, (c i).val n ≠ (c j).val n := by
    by_contra! h
    exact c.valid adj (Subtype.ext (funext h))
  obtain ⟨n,hn⟩ := diff
  have val := congrFun e n
  cases hi : (c i).val n <;> cases hj : (c j).val n
  · exact False.elim (hn (hi.trans hj.symm))
  · have yz : y = 0 := by simpa [H,hi,hj] using val
    rw [yz,map_zero,add_zero] at e
    exact ⟨single i x e,yz⟩
  · have xz : x = 0 := by simpa [H,hi,hj] using val
    rw [xz,map_zero,zero_add] at e
    exact ⟨xz,single j y e⟩
  · exact False.elim (hn (hi.trans hj.symm))
end AffineSwitch
