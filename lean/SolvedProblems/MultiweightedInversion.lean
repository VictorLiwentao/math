module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

abbrev Series := PowerSeries ℚ

/-- Euler operator on the exponential generating series. -/
def euler (p : Series) : Series := X * derivative p

theorem coeff_euler (p : Series) (i : ℕ) : coeff i (euler p) = i*coeff i p := by
  cases i with
  | zero => simp [euler]
  | succ i => rw [euler,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

theorem weighted_convolution (a b : Series) (m k : ℕ) :
    (∑ ij∈antidiagonal m, coeff ij.1 a*((k+ij.2 : ℕ)*coeff ij.2 b)) =
      coeff m (a*(C (k:ℚ)*b+euler b)) := by
  rw [coeff_mul]
  apply sum_congr rfl
  intro ij _
  rw [map_add,coeff_C_mul,coeff_euler]
  push_cast
  ring

/-- A derivative identity which removes the need to assume a series-reversion formula. -/
theorem cancel_derivative (h : Seriesˣ) (k m : ℕ) :
    (m+1 : Series)*(↑h⁻¹ : Series)^(k+1+(m+1))*euler ((h:Series)^(k+1)) =
      -(k+1:Series)*euler ((↑h⁻¹ : Series)^(m+1)) := by
  have inv (n : ℕ) : (↑h⁻¹ : Series)^n*(h:Series)^n=1 := by rw [←mul_pow]; simp
  unfold euler
  rw [derivative_pow,derivative_pow,derivative_inv]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [show k+1+(m+1)=k+(m+2) by omega,pow_add]
  rw [show (m+1:Series)*((↑h⁻¹ : Series)^k*(↑h⁻¹ : Series)^(m+2))*
      (X*((k+1:Series)*(h:Series)^k*derivative h))=
      ((↑h⁻¹ : Series)^k*(h:Series)^k)*((m+1:Series)*(↑h⁻¹ : Series)^(m+2)*X*(k+1:Series)*derivative h) by ring]
  rw [inv,one_mul]
  ring

theorem inverse_coefficient (h : Seriesˣ) (m k : ℕ) :
    (∑ ij∈antidiagonal m, coeff ij.1 ((↑h⁻¹:Series)^(k+1+m))*
      (((k+1+ij.2:ℕ):ℚ)*coeff ij.2 ((h:Series)^(k+1)))) = if m=0 then k+1 else 0 := by
  have inv (n : ℕ) : (↑h⁻¹ : Series)^n*(h:Series)^n=1 := by rw [←mul_pow]; simp
  have poweq (d : ℕ) : (↑h⁻¹ : Series)^(k+1+d)*(h:Series)^(k+1)=(↑h⁻¹ : Series)^d := by
    rw [Nat.add_comm,pow_add,mul_assoc,inv,mul_one]
  rw [weighted_convolution,mul_add,←mul_assoc]
  rw [show (↑h⁻¹ : Series)^(k+1+m)*C ((k+1 : ℕ):ℚ)*(h:Series)^(k+1) =
      C ((k+1 : ℕ):ℚ)*((↑h⁻¹ : Series)^(k+1+m)*(h:Series)^(k+1)) by ring,poweq,map_add,coeff_C_mul]
  cases m with
  | zero => simp [coeff_mul,euler]
  | succ m =>
    have eq := congrArg (coeff (m+1) (R:=ℚ)) (cancel_derivative h k m)
    rw [show (m+1:Series)*(↑h⁻¹ : Series)^(k+1+(m+1))*euler ((h:Series)^(k+1))=
      (↑h⁻¹ : Series)^(k+1+(m+1))*euler ((h:Series)^(k+1))*(m+1:Series) by ring] at eq
    simp only [mul_add,add_mul,mul_one,one_mul,map_add,map_neg,coeff_mul_natCast,
      coeff_natCast_mul,neg_mul,coeff_euler,Nat.cast_add,Nat.cast_one] at eq
    simp only [Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one]
    nlinarith only [eq,show (0:ℚ)<m+1 by positivity]

end
end Multiweighted
