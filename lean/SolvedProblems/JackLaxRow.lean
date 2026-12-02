module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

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
