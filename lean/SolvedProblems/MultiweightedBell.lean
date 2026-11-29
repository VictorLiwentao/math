module

public import SolvedProblems.MultiweightedCounting
public import SolvedProblems.MultiweightedInversion
public import SolvedProblems.MultiweightedMobius
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def fac (n : ℕ) : ℚ := n.factorial
@[simp] theorem fac_ne (n : ℕ) : fac n≠0 := by simp [fac,Nat.factorial_ne_zero]
@[simp] theorem fac_succ (n : ℕ) : fac (n+1)=(n+1)*fac n := by simp [fac,Nat.factorial_succ]

theorem div_sum_terms {ι : Type*} (s : Finset ι) (f : ι → ℚ) (c : ℚ) :
    (∑ i ∈ s,f i)/c = ∑ i ∈ s,f i/c := by simp [div_eq_mul_inv,sum_mul]

def hseries (r : ℕ) : Series := mk fun j => (Nat.multichoose r j:ℚ)/fac (j+1)

def box (r : ℕ) : Series := X*hseries r

theorem h_constant (r) : constantCoeff (hseries r)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply]; simp [hseries,fac]

theorem dbox (r j : ℕ) : coeff j (derivative (box r))=(Nat.multichoose r j:ℚ)/fac j := by
  rw [coeff_derivative,box,coeff_succ_X_mul,hseries,coeff_mk,fac_succ]
  have : (j:ℚ)+1≠0 := by positivity
  field_simp

theorem normalized_power (r n k : ℕ) :
    coeff (n+1) ((box r)^(k+1))/fac (k+1) =
      (∑ j : Fin (n+1),((Nat.multichoose r j:ℚ)/fac j)*
        (coeff (n-j.val) ((box r)^k)/fac k))/(n+1) := by
  have e := congrArg (coeff n (R:=ℚ)) (derivative_pow (box r) (k+1))
  rw [coeff_derivative,show ((k+1:ℕ):Series)*(box r)^(k+1-1)*derivative (box r)=
      ((k+1:ℕ):Series)*(derivative (box r)*(box r)^k) by simp; ring,
    coeff_natCast_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simp only [dbox,Nat.cast_add,Nat.cast_one] at e
  rw [← Fin.sum_univ_eq_sum_range (fun j => (Nat.multichoose r j:ℚ)/fac j*coeff (n-j) ((box r)^k))] at e
  simp_rw [← mul_div_assoc,←div_sum_terms]
  rw [fac_succ]
  have hn : (n:ℚ)+1≠0 := by positivity
  have hk : (k:ℚ)+1≠0 := by positivity
  simp_rw [div_mul_eq_mul_div] at e
  field_simp
  linear_combination e

theorem card_div_factorial (n k r : ℕ) :
    (Fintype.card (Part n k r):ℚ)/fac n = coeff n ((box r)^k)/fac k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [fac,Fintype.card_unique]
    | succ n =>
      haveI : IsEmpty (Part (n+1) 0 r) := ⟨fun p => (p.block 0).elim0⟩
      simp [coeff_one]
  | succ k ih =>
    cases n with
    | zero =>
      haveI : IsEmpty (Part 0 (k+1) r) := ⟨fun p => by have := p.blocks_le; omega⟩
      simp [coeff_zero_eq_constantCoeff_apply,box]
    | succ n =>
      rw [partition_count,normalized_power]
      push_cast
      simp_rw [← ih]
      rw [div_sum_terms,div_sum_terms]
      apply sum_congr rfl
      intro j _
      have he : (n.choose j:ℚ)*fac j*fac (n-j.val)=fac n := by
        unfold fac
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
      have hn : (n:ℚ)+1≠0 := by positivity
      rw [fac_succ]
      field_simp
      linear_combination (Nat.multichoose r j:ℚ)*Fintype.card (Part (n-j.val) k r)*he

theorem card_power {n k r : ℕ} (hk : k≤n) : (Fintype.card (Part n k r):ℚ)=
    fac n /fac k * coeff (n-k) ((hseries r)^k) := by
  have e := card_div_factorial n k r
  rw [box,mul_pow,coeff_X_pow_mul'] at e
  simp only [hk,ite_true] at e
  field_simp at e ⊢
  linarith

end
end Multiweighted
