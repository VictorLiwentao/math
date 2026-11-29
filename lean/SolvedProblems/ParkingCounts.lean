module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section
namespace Parking
open Finset
variable {R : Type*} [CommSemiring R]

def layer (D Z : R) (s : ℕ) (p : ℕ→ℕ→R) (a b : ℕ) : R :=
  if a≤b then
    ∑ h ∈ range (a+1), (a.choose h:R) * ∑ z ∈ range (s+1),
      (((z+1).choose b:R)*D*p h z + (z.choose b:R)*Z*p (h+1) z)
  else 0

def count (D Z : R) : ℕ→ℕ→ℕ→R
  | 0,a,b => if a=0 ∧ b=0 then 1 else 0
  | s+1,a,b => layer D Z s (count D Z s) a b

theorem count_out (D Z : R) (s a b : ℕ) (h : b<a) : count D Z s a b=0 := by
  cases s with
  | zero => simp [count,show a≠0 by omega]
  | succ s => simp [count,layer,h.not_ge]

theorem map_count {T : Type*} [CommSemiring T] (F : R→+*T) (D Z : R) (s a b : ℕ) :
    F (count D Z s a b) = count (F D) (F Z) s a b := by
  induction s generalizing a b with
  | zero => by_cases h : a=0 ∧ b=0 <;> simp [count,h]
  | succ s ih =>
    by_cases h : a≤b <;> simp [count,layer,h,map_sum,ih]

end Parking
