module
public import SolvedProblems.JackLaxRowEigen
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace JackLaxRow
open MvPolynomial
variable {R : Type*} [CommRing R]

/-- In these sums the variable numbered i represents V_(i+1). -/
def diagonal (n : ℕ) (p : Powers R) : Powers R :=
  ∑ i ∈ Finset.range n, (i:Powers R)*X i*weighted i p
def splitCycles (n : ℕ) (p : Powers R) : Powers R :=
  ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (n-(i+1)), X i*X k*weighted (i+k+1) p
def joinCycles (n : ℕ) (p : Powers R) : Powers R :=
  ∑ c ∈ Finset.range n, X c*∑ i ∈ Finset.range c, weighted i (weighted (c-1-i) p)
def cutAndJoin (e f : R) (n : ℕ) (p : Powers R) : Powers R :=
  C (e+f)*diagonal n p + splitCycles n p - C (e*f)*joinCycles n p

private theorem wc (k : ℕ) (a : R) (p : Powers R) :
    weighted k (C a*p)=C a*weighted k p := by
  simp [weighted,pderiv_C_mul]
  ring

private theorem two_weights (e : R) {n a b : ℕ} :
    C e * weighted b (weighted a (jack e n))=weighted (a+b+1) (jack e n) := by
  rw [weighted_jack,wc,weighted_jack,weighted_jack]
  have eq : n-(a+1)-(b+1)=n-((a+b+1)+1) := by omega
  have D := Nat.descFactorial_mul_descFactorial (n:=n) (k:=a+1) (m:=a+b+1+1) (by omega)
  have E : a+b+1+1-(a+1)=b+1 := by omega
  rw [E] at D
  rw [eq,←D]
  simp [Nat.cast_mul,pow_add,pow_succ,map_mul]
  ring

private theorem join_diagonal (e : R) (n : ℕ) :
    C e*joinCycles n (jack e n)=diagonal n (jack e n) := by
  unfold joinCycles diagonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [mul_left_comm,Finset.mul_sum]
  have eq (i : ℕ) (hi : i∈Finset.range c) :
      C e*weighted i (weighted (c-1-i) (jack e n))=weighted c (jack e n) := by
    rw [two_weights]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl eq]
  simp [nsmul_eq_mul]
  ring

/-- Weighted Euler identity for the row cycle polynomial. -/
theorem row_euler (e : R) (n : ℕ) :
    (n:Powers R)*jack e n=∑ i ∈ Finset.range n,X i*weighted i (jack e n) := by
  cases n with
  | zero => simp
  | succ m =>
    nth_rw 1 [cycle_recursion]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [weighted_jack,Nat.succ_descFactorial_succ,Nat.succ_sub_succ]
    simp [Nat.cast_mul,map_mul]
    ring

private theorem split_diagonal (e : R) (n : ℕ) :
    C e*diagonal n (jack e n)+splitCycles n (jack e n)=
    (n:Powers R)*((n-1:ℕ):Powers R)*C e*jack e n := by
  have eq (i : ℕ) (hi : i∈Finset.range n) :
      C e*((i:Powers R)*X i*weighted i (jack e n))+
        (∑ k ∈ Finset.range (n-(i+1)),X i*X k*weighted (i+k+1) (jack e n)) =
        ((n-1:ℕ):Powers R)*C e*(X i*weighted i (jack e n)) := by
    have D (k : ℕ) : X i*X k*weighted (i+k+1) (jack e n) =
        (C e*X i*C ((n.descFactorial (i+1):R)*e^i)) *
          (X k*weighted k (jack e (n-(i+1)))) := by
      rw [←two_weights (a:=i) (b:=k),weighted_jack,wc]
      ring
    simp_rw [D]
    rw [←Finset.mul_sum,←row_euler,weighted_jack]
    have H : ((n-(i+1):ℕ):Powers R)+(i:Powers R)=((n-1:ℕ):Powers R) := by
      have h := Finset.mem_range.mp hi
      rw [←Nat.cast_add,show n-(i+1)+i=n-1 by omega]
    rw [←H]
    ring
  unfold diagonal splitCycles
  rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_congr rfl eq,←Finset.mul_sum,←row_euler]
  ring

/-- The symmetric component meets the actual twice-normalized Jack
cut-and-join equation with twice the content sum of an n-box row. -/
theorem symmetric_eigenvalue (e f : R) (n : ℕ) :
    cutAndJoin e f n (jack e n)=C ((n:R)*((n-1:ℕ):R)*e)*jack e n := by
  unfold cutAndJoin
  rw [map_add,show C (e*f)*joinCycles n (jack e n) =
    C f*(C e*joinCycles n (jack e n)) by rw [map_mul]; ring,join_diagonal]
  simp only [map_mul,map_natCast]
  linear_combination split_diagonal e n

/-- Keeping only V₁ gives exactly V₁ⁿ, fixing the row Jack normalization. -/
theorem row_normalization (e t : R) (n : ℕ) :
    MvPolynomial.eval (fun i : ℕ => if i=0 then t else 0) (jack e n)=t^n := by
  induction n with
  | zero => simp [jack]
  | succ n ih =>
    rw [cycle_recursion,map_sum]
    rw [Finset.sum_eq_single 0]
    · simp [ih,pow_succ,mul_comm]
    · intro j hj hn
      simp [hn]
    · simp

end JackLaxRow
