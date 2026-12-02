module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
noncomputable section
namespace JackLaxRow
open MvPolynomial
variable {R : Type*} [CommRing R]
abbrev Powers (R : Type*) [CommRing R] := MvPolynomial ℕ R

/-- The variable with index i is the power sum V_(i+1). Growing an existing
cycle of length i+1 has i+1 choices for the insertion site. -/
def extendCycle : Derivation R (Powers R) (Powers R) :=
  mkDerivation R (fun j : ℕ => ((j+1:ℕ):Powers R)*X (j+1))
@[simp] theorem extend_X (j : ℕ) :
    extendCycle (X j : Powers R)=((j+1:ℕ):Powers R)*X (j+1) := mkDerivation_X _ _ _

/-- Insert a singleton into the cycle index or grow one of its cycles. -/
def insert (e : R) (p : Powers R) := X 0*p+C e*extendCycle p
def jack (e : R) : ℕ→Powers R
  | 0 => 1
  | n+1 => insert e (jack e n)

private theorem extend_C (r : R) : extendCycle (C r : Powers R)=0 := by
  exact (extendCycle (R:=R)).map_algebraMap r

private theorem insert_C_mul (e a : R) (p : Powers R) :
    insert e (C a*p)=C a*insert e p := by
  unfold insert
  rw [Derivation.leibniz,extend_C]
  simp only [smul_eq_mul,mul_zero,zero_add,add_zero]
  ring

private theorem commutator_on {k m : ℕ} (a : Powers R)
    (h : ∀ j : ℕ, pderiv k (extendCycle (X j))-extendCycle (pderiv k (X j))=a*pderiv m (X j))
    (p : Powers R) : pderiv k (extendCycle p)-extendCycle (pderiv k p)=a*pderiv m p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [extend_C]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp+hq
  | mul_X p j hp =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    linear_combination X j*hp+p*h j

private theorem commutator_zero (p : Powers R) :
    pderiv 0 (extendCycle p)-extendCycle (pderiv 0 p)=0 := by
  have g (j : ℕ) : pderiv 0 (extendCycle (X j))-extendCycle (pderiv 0 (X j)) =
      (0 : Powers R)*pderiv 0 (X j) := by
    by_cases e : j=0
    · subst j
      simp [extend_X,pderiv_mul,pderiv_X,Pi.single_apply]
    · simp [extend_X,pderiv_mul,pderiv_X,Pi.single_apply,e,Ne.symm e]
  simpa using commutator_on 0 g p

private theorem commutator_succ (k : ℕ) (p : Powers R) :
    pderiv (k+1) (extendCycle p)-extendCycle (pderiv (k+1) p)=
      ((k+1:ℕ):Powers R)*pderiv k p := by
  apply commutator_on
  intro j
  by_cases e : j=k
  · subst j
    simp [extend_X,pderiv_mul,pderiv_X,Pi.single_apply]
  · by_cases f : j=k+1
    · subst j
      simp [extend_X,pderiv_mul,pderiv_X,Pi.single_apply]
    · simp [extend_X,pderiv_mul,pderiv_X,Pi.single_apply,e,Ne.symm e,f,Ne.symm f]

def weighted (k : ℕ) (p : Powers R) := ((k+1:ℕ):Powers R)*pderiv k p

private theorem weighted_zero_insert (e : R) (p : Powers R) :
    weighted 0 (insert e p)=p+insert e (weighted 0 p) := by
  have H := commutator_zero p
  simp [weighted,insert,pderiv_mul,pderiv_C,pderiv_X,sub_eq_zero.mp H]
  ring

private theorem weighted_succ_insert (e : R) (k : ℕ) (p : Powers R) :
    weighted (k+1) (insert e p)=insert e (weighted (k+1) p) +
      C (((k+2:ℕ):R)*e)*weighted k p := by
  have H := commutator_succ k p
  have h₂ : (C (2:R) : Powers R)=2 := map_ofNat C 2
  have hh := sub_eq_iff_eq_add.mp H
  simp [weighted,insert,pderiv_mul,pderiv_C,pderiv_X,Pi.single_apply,Derivation.leibniz,hh,smul_eq_mul,h₂]
  ring

private theorem factorial_add (n k : ℕ) : (n+1).descFactorial (k+1) =
    n.descFactorial (k+1)+(k+1)*n.descFactorial k := by
  rw [Nat.succ_descFactorial_succ]
  nlinarith [Nat.descFactorial_mul_self n k]

/-- In particular every weighted first power-sum derivative in the
marked one-row formula has the required integral falling-factorial factor. -/
theorem weighted_jack (e : R) (n k : ℕ) :
    weighted k (jack e n)=C ((n.descFactorial (k+1):R)*e^k)*jack e (n-(k+1)) := by
  have h₂ : (C (2:R) : Powers R)=2 := map_ofNat C 2
  induction n generalizing k with
  | zero => simp [jack,weighted,Nat.zero_descFactorial_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [jack,weighted_zero_insert,ih,insert_C_mul]
      cases n with
      | zero => simp [jack]
      | succ n =>
        simp [jack,Nat.descFactorial_one,Nat.cast_add]
        ring
    | succ k =>
      rw [jack,weighted_succ_insert,ih,ih,insert_C_mul]
      by_cases hn : k+2≤n
      · have I : (n-(k+1+1)).succ=n-(k+1) := by omega
        have J : n+1-(k+2)=n-(k+1) := by omega
        rw [←jack,I,J,factorial_add]
        simp [Nat.cast_add,Nat.cast_mul,pow_succ,h₂]
        ring
      · have Z := Nat.descFactorial_of_lt (by omega : n<k+2)
        have J : n+1-(k+2)=n-(k+1) := by omega
        rw [Z,J,factorial_add,Z]
        simp [Nat.cast_add,Nat.cast_mul,pow_succ,h₂]
        ring

private theorem eval_sum (S : Finset ℕ) (f : ℕ→Derivation R (Powers R) (Powers R)) (p : Powers R) :
    (∑ i ∈ S, f i) p = ∑ i ∈ S, f i p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,Derivation.add_apply,ih]

private theorem extend_on (p : Powers R) (S : Finset ℕ) (h : p.vars⊆S) :
    extendCycle p = ∑ i ∈ S, X (i+1)*weighted i p := by
  let D : ℕ→Derivation R (Powers R) (Powers R) :=
    fun i => (((i+1:ℕ):Powers R)*X (i+1)) • pderiv i
  have equal : extendCycle p = (∑ j ∈ S,D j) p := by
    apply derivation_eq_of_forall_mem_vars
    intro i hi
    rw [eval_sum,extend_X]
    simp [D,Derivation.smul_apply,pderiv_X,Pi.single_apply,h hi]
  rw [equal,eval_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [D,weighted,Derivation.smul_apply,smul_eq_mul]
  ring

theorem cycle_recursion (e : R) (n : ℕ) :
    jack e (n+1)= ∑ k ∈ Finset.range (n+1),
      X k*C ((n.descFactorial k:R)*e^k)*jack e (n-k) := by
  let p := jack e n
  let S := p.vars ∪ Finset.range n
  have T : extendCycle p=∑ k ∈ Finset.range n,X (k+1)*weighted k p := by
    rw [extend_on p S (Finset.subset_union_left)]
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro k hk hk'
    have big : n<k+1 := by simp only [Finset.mem_range] at hk'; omega
    simp only [p,weighted_jack,Nat.descFactorial_of_lt big,Nat.cast_zero,zero_mul,map_zero,mul_zero]
  rw [jack,insert,T,Finset.mul_sum,Finset.sum_range_succ']
  simp only [Nat.descFactorial_zero,Nat.cast_one,pow_zero,mul_one,map_one,Nat.sub_zero,
    mul_assoc,one_mul,zero_add]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [p]
  rw [weighted_jack]
  simp [pow_succ,map_mul]
  ring

end JackLaxRow

namespace JackLaxRow
open MvPolynomial
variable {R : Type*} [CommRing R]

abbrev Marked (R : Type*) [CommRing R] := ℕ → Powers R
/-- Coefficient of wᵈ for the normalized rightmost addable box of a row. -/
def right (e : R) (n d : ℕ) : Powers R := C ((n.descFactorial d:R)*e^d)*jack e (n-d)
def upper (n d : ℕ) (v : Marked R) : Powers R :=
  ∑ k ∈ Finset.range (n-d), X k*v (d+k+1)
def contracted (d : ℕ) (v : Marked R) : Powers R :=
  ∑ k ∈ Finset.range d, weighted k (v (d-1-k))
/-- The two-parameter Nazarov–Sklyanin Lax operator at the wᵈ coefficient
of a weighted homogeneous polynomial of degree n. -/
def lax (e f : R) (n d : ℕ) (v : Marked R) : Powers R :=
  C ((e+f)*d)*v d + upper n d v-C (e*f)*contracted d v

private theorem rising_split (n d k : ℕ) :
    n.descFactorial (d+k+1)=n.descFactorial d*(n-d).descFactorial (k+1) := by
  have H := Nat.descFactorial_mul_descFactorial (n:=n) (k:=d) (m:=d+k+1) (by omega)
  have E : d+k+1-d=k+1 := by omega
  simpa [E,Nat.mul_comm] using H.symm

private theorem upper_right (e : R) (n d : ℕ) :
    upper n d (right e n) = C (((n-d:ℕ):R)*e)*right e n d := by
  generalize hm : n-d=m
  cases m with
  | zero => simp [upper,hm]
  | succ m =>
    unfold upper right
    rw [hm,cycle_recursion,←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have jm : n-(d+k+1)=m-k := by omega
    have F := rising_split n d k
    rw [F,hm,Nat.succ_descFactorial_succ,jm]
    simp [Nat.cast_mul,pow_add,pow_succ,map_mul]
    ring

private theorem weighted_C (k : ℕ) (a : R) (p : Powers R) :
    weighted k (C a*p)=C a*weighted k p := by
  simp [weighted,pderiv_C_mul]
  ring

private theorem contracted_right (e : R) (n d : ℕ) :
    C e*contracted d (right e n)=(d : Powers R)*right e n d := by
  unfold contracted
  rw [Finset.mul_sum]
  have S (k) (hk : k∈Finset.range d) :
      C e*weighted k (right e n (d-1-k))=right e n d := by
    let j:= d-1-k
    have a := Finset.mem_range.mp hk
    have jd : j+k+1=d := by dsimp [j]; omega
    have jd' : n-j-(k+1)=n-d := by omega
    have F : n.descFactorial j*(n-j).descFactorial (k+1)=n.descFactorial d := by
      rw [←rising_split,jd]
    have ex : e^j*e^k*e=e^d := by rw [←pow_add,←pow_succ,jd]
    change C e*weighted k (right e n j)=right e n d
    rw [right,weighted_C,weighted_jack,right,jd',←F,←ex]
    simp [Nat.cast_mul,map_mul]
    ring
  rw [Finset.sum_congr rfl S]
  simp [nsmul_eq_mul]

theorem right_eigenvalue (e f : R) (n d : ℕ) (hd : d≤n) :
    lax e f n d (right e n)=C ((n:R)*e)*right e n d := by
  unfold lax
  rw [upper_right,show C (e*f)*contracted d (right e n) =
    C f*(C e*contracted d (right e n)) by rw [map_mul]; ring,contracted_right e n d]
  have cast : ((n-d:ℕ):R)+(d:R)=(n:R) := by rw [←Nat.cast_add,Nat.sub_add_cancel hd]
  rw [←cast]
  simp [map_add,map_mul]
  ring

theorem right_vanishes (e : R) {n d : ℕ} (h : n<d) : right e n d=0 := by
  simp [right,Nat.descFactorial_of_lt h]

theorem right_eigenvalue_all (e f : R) (n d : ℕ) :
    lax e f n d (right e n)=C ((n:R)*e)*right e n d := by
  by_cases hd : d≤n
  · exact right_eigenvalue e f n d hd
  unfold lax
  rw [upper_right,show C (e*f)*contracted d (right e n) =
    C f*(C e*contracted d (right e n)) by rw [map_mul]; ring,contracted_right e n d,
    right_vanishes e (Nat.lt_of_not_ge hd)]
  ring

/-- The normalized constant marked component is the integral one-row cycle index. -/
theorem right_constant (e : R) (n : ℕ) : right e n 0=jack e n := by simp [right]

end JackLaxRow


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


namespace JackLaxRow
open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_jack (φ : R →+* S) (e : R) (n : ℕ) :
    MvPolynomial.map φ (jack e n)=jack (φ e) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [jack]
    | succ n =>
      rw [cycle_recursion e n,cycle_recursion (φ e) n,map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.map_C,ih _ (by omega)]
      simp

/-- Multiplying the k-th power sum by tᵏ scales the degree-n row by tⁿ. -/
theorem scale_jack (e t : R) (V : ℕ→R) (n : ℕ) :
    eval (fun k => t^(k+1)*V k) (jack e n)=t^n*eval V (jack e n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [jack]
    | succ n =>
      rw [cycle_recursion,map_sum,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have deg : k+1+(n-k)=n+1 := by have := Finset.mem_range.mp hk; omega
      have hpow : t^(n+1)=t^(k+1)*t^(n-k) := by rw [←pow_add,deg]
      simp only [map_mul,eval_X,eval_C,ih (n-k) (by omega),hpow]
      ring

def markedPolynomial (n : ℕ) (v : Marked R) : Polynomial (Powers R) :=
  ∑ d ∈ Finset.range (n+1), Polynomial.monomial d (v d)

theorem marked_coeff (n : ℕ) (v : Marked R) (h : ∀ d, n<d → v d=0) :
    (markedPolynomial n v).coeff = v := by
  funext j
  by_cases hj : j≤n
  · simp [markedPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hj,Nat.lt_succ_iff]
  · simp [markedPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hj,Nat.lt_succ_iff,
      h j (Nat.lt_of_not_ge hj)]

def normalized (e f : R) (n : ℕ) (content : R) (J : Powers R) (F : Polynomial (Powers R)) : Prop :=
  F.coeff 0=J ∧ ∀ d, lax e f n d F.coeff=C content*F.coeff d

theorem right_normalized (e f : R) (n : ℕ) : normalized e f n ((n:R)*e) (jack e n)
    (markedPolynomial n (right e n)) := by
  unfold normalized
  rw [marked_coeff n _ (fun _ => right_vanishes e)]
  exact ⟨right_constant ..,right_eigenvalue_all e f n⟩

theorem bottom_normalized (e f : R) (n : ℕ) : normalized e f (n+1) f (jack e (n+1))
    (markedPolynomial (n+1) (bottom e f n)) := by
  unfold normalized
  rw [marked_coeff (n+1) _ (fun _ => bottom_vanishes e f)]
  exact ⟨bottom_constant ..,bottom_eigenvalue e f n⟩

private theorem normalized_swap (e f c : R) (n : ℕ) (J : Powers R) (F : Polynomial (Powers R)) :
    normalized f e n c J F ↔ normalized e f n c J F := by
  simp only [normalized,lax,add_comm f e,mul_comm f e]

abbrev Parameters := MvPolynomial (Fin 2) ℤ
def firstParameter : Parameters := X 0
def secondParameter : Parameters := X 1

/-- Both addable boxes of each nonempty row have normalized witnesses in
ℤ[ε₁,ε₂][V₁,V₂,…][w]; the zero-box row has its unique outward corner. -/
theorem integral_rows (n : ℕ) :
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter n
      ((n:Parameters)*firstParameter) (jack firstParameter n) F) ∧
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter (n+1)
      secondParameter (jack firstParameter (n+1)) F) :=
  ⟨⟨_,right_normalized ..⟩,⟨_,bottom_normalized ..⟩⟩

/-- With transposed shape the two addable contents and the Jack row
parameter interchange. The Lax operator is symmetric in its parameters. -/
theorem integral_columns (n : ℕ) :
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter n
      ((n:Parameters)*secondParameter) (jack secondParameter n) F) ∧
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter (n+1)
      firstParameter (jack secondParameter (n+1)) F) := by
  constructor
  · exact ⟨_,(normalized_swap ..).mp (right_normalized secondParameter firstParameter n)⟩
  · exact ⟨_,(normalized_swap ..).mp (bottom_normalized secondParameter firstParameter n)⟩

end JackLaxRow
