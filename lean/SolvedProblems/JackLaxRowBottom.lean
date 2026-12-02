module
public import SolvedProblems.JackLaxRowEigen
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace JackLaxRow
open MvPolynomial
variable {R : Type*} [CommRing R]

def singleton (e : R) (n d : ℕ) : Powers R := if d=0 then jack e n else 0
def tail (e : R) (n d : ℕ) : Powers R :=
  Nat.casesOn d 0 (fun j => right e n j)

/-- At n+1 boxes, the downward corner has content f. The displayed marked
coefficients are integral and use no division by n+1 or by a deformation parameter. -/
def bottom (e f : R) (n d : ℕ) := singleton e (n+1) d+C f*tail e n d

private theorem weighted_smul (a : R) (k : ℕ) (p q : Powers R) :
    weighted k (p+C a*q)=weighted k p+C a*weighted k q := by
  simp [weighted,pderiv_C_mul]
  ring

private theorem lax_sum (e f a : R) (n d : ℕ) (b v : Marked R) :
    lax e f n d (fun j => b j+C a*v j)=lax e f n d b+C a*lax e f n d v := by
  have U : upper n d (fun j => b j+C a*v j)=upper n d b+C a*upper n d v := by
    simp only [upper,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have D : contracted d (fun j => b j+C a*v j)=contracted d b+C a*contracted d v := by
    simp only [contracted,weighted_smul,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [lax,U,D]
  ring

private theorem tail_at_zero (e f : R) (n : ℕ) : lax e f (n+1) 0 (tail e n)=jack e (n+1) := by
  rw [lax,cycle_recursion]
  simp [upper,contracted,tail,right,mul_assoc]

private theorem tail_at_succ (e f : R) (n d : ℕ) :
    lax e f (n+1) (d+1) (tail e n)=C (((n+1:ℕ):R)*e+f)*tail e n (d+1) := by
  have U : upper (n+1) (d+1) (tail e n)=upper n d (right e n) := by
    unfold upper
    rw [Nat.succ_sub_succ]
    apply Finset.sum_congr rfl
    intro j _
    simp [Nat.succ_add,tail,Nat.add_assoc]
  have D : contracted (d+1) (tail e n)=contracted d (right e n) := by
    unfold contracted
    rw [Finset.sum_range_succ]
    simp [tail,weighted]
    apply Finset.sum_congr rfl
    intro j hj
    have eq : d-j=(d-1-j)+1 := by have := Finset.mem_range.mp hj; omega
    rw [eq]
  have H := right_eigenvalue_all e f n d
  unfold lax at H ⊢
  rw [U,D]
  change C ((e+f)*(d+1:ℕ))*right e n d + upper n d (right e n)-C (e*f)*contracted d (right e n)=_
  simp only [tail,Nat.cast_succ,map_add,map_mul,map_one] at *
  linear_combination H

private theorem singleton_zero (e f : R) (n : ℕ) : lax e f (n+1) 0 (singleton e (n+1))=0 := by
  simp [lax,upper,contracted,singleton]

private theorem singleton_succ (e f : R) (n d : ℕ) :
    lax e f (n+1) (d+1) (singleton e (n+1))= -C (((n+1:ℕ):R)*e*f)*tail e n (d+1) := by
  have H : contracted (d+1) (singleton e (n+1))=weighted d (jack e (n+1)) := by
    unfold contracted
    rw [Finset.sum_range_succ]
    have Z (i : ℕ) (hi : i∈Finset.range d) : weighted i (singleton e (n+1) ((d+1)-1-i))=0 := by
      have ne : d-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [singleton,ne,weighted]
    rw [Finset.sum_eq_zero Z]
    simp [singleton]
  unfold lax
  rw [H,weighted_jack,Nat.succ_descFactorial_succ]
  simp [singleton,upper,tail,right,Nat.succ_descFactorial_succ,map_mul]
  ring

theorem bottom_eigenvalue (e f : R) (n d : ℕ) :
    lax e f (n+1) d (bottom e f n)=C f*bottom e f n d := by
  unfold bottom
  rw [lax_sum]
  cases d with
  | zero => rw [singleton_zero,tail_at_zero]; simp [singleton,tail]
  | succ d =>
    rw [singleton_succ,tail_at_succ e f n d]
    simp [singleton,map_mul,map_add]
    ring

theorem bottom_vanishes (e f : R) {n d : ℕ} (h : n+1<d) : bottom e f n d=0 := by
  cases d with
  | zero => omega
  | succ d => simp [bottom,singleton,tail,right_vanishes e (Nat.succ_lt_succ_iff.mp h)]

theorem bottom_constant (e f : R) (n : ℕ) : bottom e f n 0=jack e (n+1) := by
  simp [bottom,singleton,tail]

end JackLaxRow

