module

public import SolvedProblems.MultiweightedBell
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section
namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

/-- Q for d+2 colors. -/
def denominator (d : ℕ) : Series := ∑ j∈range (d+1), C ((d.choose j:ℚ)/fac (j+1))*X^j

theorem coeff_denominator (d j : ℕ) : coeff j (denominator d)=(d.choose j:ℚ)/fac (j+1) := by
  unfold denominator
  rw [map_sum]
  simp_rw [coeff_C_mul_X_pow]
  by_cases h : j≤d
  · rw [sum_eq_single j]
    · simp
    · intro i _ ne; simp [Ne.symm ne]
    · simp [h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,zero_div]
    apply sum_eq_zero; intro i hi
    exact if_neg (by have := mem_range.mp hi; omega)

theorem h_laguerre (d : ℕ) : hseries (d+2)=denominator d*exp ℚ := by
  ext m
  rw [coeff_mul]
  simp only [hseries,coeff_mk,coeff_denominator,coeff_exp,Algebra.algebraMap_self_apply]
  rw [div_eq_iff (fac_ne _),Nat.multichoose_eq,show d+2+m-1=d+(m+1) by omega,Nat.add_choose_eq,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro ij hij
  have e : ij.1+ij.2=m := mem_antidiagonal.mp hij
  have H : ((m+1).choose ij.2:ℚ)*fac ij.2*fac (ij.1+1)=fac (m+1) := by
    have t : m+1-ij.2=ij.1+1 := by omega
    rw [←t]
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : ij.2≤m+1)
  push_cast
  change (d.choose ij.1:ℚ)*((m+1).choose ij.2:ℚ) =
    ((d.choose ij.1:ℚ)/fac (ij.1+1)*(1/fac ij.2))*fac (m+1)
  field_simp
  linear_combination (d.choose ij.1:ℚ)*H

theorem den_const (d : ℕ) : constantCoeff (denominator d)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_denominator]; simp [fac]

def exponential (x : ℚ) : Series := rescale x (exp ℚ)

theorem exponential_add (x y : ℚ) : exponential x*exponential y=exponential (x+y) :=
  exp_mul_exp_eq_exp_add x y

theorem exponential_pow (x : ℚ) (k : ℕ) : exponential x ^k=exponential (x*k) := by
  induction k with
  | zero => simp [exponential,rescale_zero]
  | succ k ih => rw [pow_succ,ih,exponential_add]; push_cast; congr 1; ring

theorem rescale_exponential (x t : ℚ) : rescale t (exponential x)=exponential (x*t) := by
  exact rescale_rescale _ _ _

def expUnit (x : ℚ) : Seriesˣ where
  val := exponential x
  inv := exponential (-x)
  val_inv := by rw [exponential_add]; simp [exponential,rescale_zero]
  inv_val := by rw [exponential_add]; simp [exponential,rescale_zero]

def denUnit (d : ℕ) : Seriesˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (denominator d)) by rw [den_const]; exact isUnit_one)).unit

@[simp] theorem denUnit_coe (d : ℕ) : (denUnit d : Series)=denominator d := IsUnit.unit_spec _

end
end Multiweighted
