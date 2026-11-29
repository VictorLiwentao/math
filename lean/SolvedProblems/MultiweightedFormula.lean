module

public import SolvedProblems.MultiweightedDenominator
public import SolvedProblems.MultiweightedWhitney
public import SolvedProblems.MultiweightedRefinement
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

theorem h_unit_factors (d) : (h_is_unit (d+2)).unit=expUnit 1*denUnit d := by
  apply Units.ext
  simp [IsUnit.unit_spec,expUnit,exponential,h_laguerre,mul_comm]

/-- Equal-variable characteristic polynomial at x, graded by blocks minus one.
Here N+1 is the size of the underlying label set. -/
def blockPolynomial (r N : ℕ) (x : ℚ) : ℚ :=
  ∑ j : Fin (N+1), whitney (N+1) (j+1) r*x^j.val

/-- The same actual Möbius sum, now graded by the rank N-j. -/
def rankPolynomial (r N : ℕ) (t : ℚ) : ℚ :=
  ∑ j : Fin (N+1), whitney (N+1) (j+1) r*t^(N-j.val)

theorem coeff_exponential (x : ℚ) (i : ℕ) : coeff i (exponential x)=x^i/fac i := by
  simp [exponential,coeff_rescale,coeff_exp,fac,div_eq_mul_inv]

theorem block_coefficient (r N : ℕ) (x : ℚ) :
    blockPolynomial r N x = fac N * coeff N (exponential x*((↑(hUnit r)⁻¹:Series)^(N+1))) := by
  unfold blockPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun j => whitney (N+1) (j+1) r * x^j),coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [whitney_formula r N j (Nat.le_of_lt_succ (mem_range.mp hj)),candidate,coeff_exponential]
  ring

theorem rank_coefficient (r N : ℕ) (t : ℚ) : rankPolynomial r N t =
    fac N * coeff N (exp ℚ*rescale t ((↑(hUnit r)⁻¹:Series)^(N+1))) := by
  unfold rankPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun j => whitney (N+1) (j+1) r * t^(N-j)),coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [whitney_formula r N j (Nat.le_of_lt_succ (mem_range.mp hj)),candidate,coeff_rescale,coeff_exp]
  simp [fac,div_eq_mul_inv]; ring

theorem inverse_power (d n : ℕ) : ((↑(hUnit (d+2))⁻¹:Series)^n) =
    exponential (-(n:ℚ)) * (↑(denUnit d)⁻¹:Series)^n := by
  rw [hUnit,h_unit_factors,mul_inv_rev,Units.val_mul,mul_pow]
  change _*exponential (-1)^n=_
  rw [exponential_pow,neg_one_mul,mul_comm]

/-- The inverse of Q(d) in the formal series ring. -/
theorem den_inverse (d : ℕ) : (↑(denUnit d)⁻¹ : Series)=(denominator d)⁻¹ := by
  have h : constantCoeff (denominator d)≠0 := by rw [den_const]; exact one_ne_zero
  calc
    _ = (↑(denUnit d)⁻¹ : Series) *((denominator d)*(denominator d)⁻¹) := by rw [PowerSeries.mul_inv_cancel _ h,mul_one]
    _ = _ := by rw [←mul_assoc,← denUnit_coe,Units.inv_mul,one_mul]

/-- The stated Lagrange coefficient formula for all numbers d+2 of colors
and all nonempty finite label sets. Arithmetic takes place over the rationals. -/
theorem block_formula (d N : ℕ) (x : ℚ) : blockPolynomial (d+2) N x =
    fac N * coeff N (exponential (x-(N+1:ℚ)) * ((denominator d)⁻¹)^(N+1)) := by
  rw [block_coefficient,inverse_power,←mul_assoc,exponential_add,sub_eq_add_neg,den_inverse]
  push_cast <;> rfl

theorem rank_formula (d N : ℕ) (t : ℚ) : rankPolynomial (d+2) N t =
    fac N * coeff N (exponential (1-(N+1:ℚ)*t) * (rescale t (denominator d))⁻¹^(N+1)) := by
  have hinv : rescale t ((denominator d)⁻¹)=(rescale t (denominator d))⁻¹ := by
    have h : constantCoeff (denominator d)≠0 := by rw [den_const]; exact one_ne_zero
    have h0 : constantCoeff (rescale t (denominator d))≠0 := by
      rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff_apply]; simpa using h
    have u := congrArg (rescale t) (PowerSeries.inv_mul_cancel _ h)
    rw [map_mul,map_one] at u
    calc
      _ = rescale t ((denominator d)⁻¹) * (rescale t (denominator d)*(rescale t (denominator d))⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ h0,mul_one]
      _ = _ := by rw [←mul_assoc,u,one_mul]
  rw [rank_coefficient,inverse_power,map_mul (rescale t),map_pow (rescale t),den_inverse,hinv,rescale_exponential,←mul_assoc]
  have ex : exp ℚ=exponential 1 := by simp [exponential]
  rw [ex,exponential_add]
  push_cast; congr 4; ring

end
end Multiweighted
