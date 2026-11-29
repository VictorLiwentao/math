module

public import SolvedProblems.WalshSlices
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

namespace CyclicWalsh
open Finset

abbrev Word := Fin 24 → Bool

def weight (x : Word) : ℕ := ∑ i, (x i).toNat

/-- Group coordinates at cyclic positions k-2+2j and k-1+2j, j=0,...,11.
Slot zero comprises the unused and linear coordinates. -/
def position (k : ℕ) : Fin 12 × Fin 2 ≃ Fin 24 :=
  finProdFinEquiv.trans (Equiv.addRight (Fin.ofNat 24 (k+22)))

def unpack (k : ℕ) (x : Word) (j : Fin 12) : Pair :=
  (x (position k (j,0)),x (position k (j,1)))

def unpair (v : Pair) (i : Fin 2) : Bool := if i.val = 0 then v.1 else v.2

def reindex (k : ℕ) : Word ≃ (Fin 12 → Pair) where
  toFun := unpack k
  invFun y i := let z := (position k).symm i; unpair (y z.1) z.2
  left_inv x := by
    funext i
    obtain ⟨⟨j,u⟩,rfl⟩ := (position k).surjective i
    simp only [Equiv.symm_apply_apply,unpack,unpair]
    fin_cases u <;> rfl
  right_inv y := by
    funext j
    simp [unpack,unpair]

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The ±1 representation of the Boolean function at weight k, computed by
multiplying the signs of its linear bit and eleven disjoint quadratic terms. -/
def termBit (j : Fin 12) (v : Pair) := if j=0 then v.2 else v.1 && v.2

def functionSign (x : Word) : ℤ := ∏ j : Fin 12, sign (termBit j (unpack (weight x) x j))

def witness (i : Fin 24) : Bool :=
  decide (4 ≤ i.val ∧ i.val < 20 ∧ (i.val % 4 = 1 ∨ i.val % 4 = 2))

def character (a x : Word) : ℤ := ∏ i, sign (a i && x i)

def walsh (a : Word) : ℤ := ∑ x : Word, functionSign x * character a x

def pairFactor (a : Word) (k : ℕ) (j : Fin 12) (z : Pair) : ℤ :=
  sign (termBit j z) * (sign (a (position k (j,0)) && z.1) * sign (a (position k (j,1)) && z.2))

theorem weight_unpack (k : ℕ) (x : Word) : (∑ j, wt (unpack k x j)) = weight x := by
  unfold weight
  rw [← (position k).sum_comp,Fintype.sum_prod_type]
  simp [unpack,wt,Fin.sum_univ_two]

theorem character_unpack (k : ℕ) (a x : Word) :
    character a x = ∏ j : Fin 12, sign (a (position k (j,0)) && (unpack k x j).1) *
      sign (a (position k (j,1)) && (unpack k x j).2) := by
  unfold character
  rw [← (position k).prod_comp,Fintype.prod_prod_type]
  simp [unpack,Fin.prod_univ_two]

theorem weigh_bound (x : Word) : weight x < 25 := by
  have h : weight x ≤ ∑ _i : Fin 24, 1 := by
    apply sum_le_sum
    intro i _
    change (x i).toNat ≤ 1
    cases x i <;> decide
  have le : weight x ≤ 24 := by simpa using h
  omega

theorem walsh_slices (a : Word) : walsh a = ∑ k : Fin 25, slice (pairFactor a k.val) k.val := by
  classical
  unfold slice
  conv_rhs =>
    arg 2
    ext k
    rw [← (reindex k.val).sum_comp]
  rw [Finset.sum_comm]
  unfold walsh
  apply sum_congr rfl
  intro x _
  have sing : ∀ k : Fin 25, (∑ j, wt (reindex k.val x j)) = weight x :=
    fun k => weight_unpack k.val x
  simp_rw [sing]
  let h : Fin 25 := ⟨weight x,weigh_bound x⟩
  have iff (k : Fin 25) : weight x = k.val ↔ k=h := ⟨fun eq => Fin.ext eq.symm,fun eq => eq ▸ rfl⟩
  simp_rw [iff]
  rw [Finset.sum_ite_eq',if_pos (mem_univ h)]
  rw [character_unpack (weight x),functionSign,← Finset.prod_mul_distrib]
  rfl

end CyclicWalsh
