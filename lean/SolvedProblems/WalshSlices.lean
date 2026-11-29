module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace CyclicWalsh
open Finset

abbrev Pair := Bool × Bool
abbrev Factor := Pair → ℤ

def wt (p : Pair) : ℕ := p.1.toNat+p.2.toNat

def slice {m : ℕ} (f : Fin m → Factor) (n : ℕ) : ℤ :=
  ∑ x : Fin m → Pair, if (∑ i, wt (x i)) = n then ∏ i, f i (x i) else 0

theorem slice_zero (f : Fin 0 → Factor) (n : ℕ) : slice f n = if n=0 then 1 else 0 := by
  simp [slice,eq_comm]

theorem slice_succ {m : ℕ} (f : Fin (m+1) → Factor) (n : ℕ) :
    slice f n = ∑ v : Pair, if wt v ≤ n then f 0 v * slice (fun i => f i.succ) (n - wt v) else 0 := by
  classical
  unfold slice
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Pair)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : wt v ≤ n
  · rw [ite_eq_left h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    by_cases e : (∑ i, wt (x i)) = n-wt v
    · have he : wt v + (∑ i, wt (x i)) = n := by omega
      rw [ite_eq_left he,ite_eq_left e]
    · have he : wt v + (∑ i, wt (x i)) ≠ n := by omega
      simp [he,e]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    simp only [Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact ite_eq_right (by omega)

def seed (k : Fin 25) : ℤ := if k.val=0 then 1 else 0

def advance (f : Factor) (row : Fin 25 → ℤ) (k : Fin 25) : ℤ :=
  ∑ v : Pair, if wt v ≤ k.val then f v * row ⟨k.val-wt v,(Nat.sub_le ..).trans_lt k.isLt⟩ else 0

/-- Certificates at each level of the factor convolution suffice to establish
the actual signed cube sum at the indicated Hamming weight. -/
theorem table_correct (m : ℕ) (f : Fin m → Factor) (tab : ℕ → Fin 25 → ℤ)
    (first : tab m = seed)
    (rec : ∀ i : Fin m, tab i.val = advance (f i) (tab (i.val+1))) :
    ∀ k : Fin 25, slice f k.val = tab 0 k := by
  induction m generalizing tab with
  | zero =>
    intro k
    rw [first,slice_zero]; rfl
  | succ m ih =>
    have tail := ih (fun i => f i.succ) (fun j => tab (j+1)) first (fun i => rec i.succ)
    intro k
    have r0 : tab 0 = advance (f 0) (tab 1) := rec (0 : Fin (m+1))
    rw [slice_succ,r0]
    unfold advance
    apply Finset.sum_congr rfl
    intro v _
    split
    · rw [tail (⟨k.val-wt v,(Nat.sub_le ..).trans_lt k.isLt⟩ : Fin 25)]
    · rfl

end CyclicWalsh
