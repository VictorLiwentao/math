module
public import SolvedProblems.BoxFourierTests
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.Holder
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Real Filter
open scoped Topology RealInnerProductSpace FourierTransform
variable {d : ℕ}

/-- Fourier density at scale t in fixed spatial coordinates. -/
def density (t : ℝ) (ξ : V d) := C d * t * (t^2+4*π^2*‖ξ‖^2)^(-((d+1:ℝ)/2))
theorem density_pos {t : ℝ} (ht : 0<t) (ξ : V d) : 0<density t ξ := by
  unfold density
  exact mul_pos (mul_pos (C_pos d) ht) (rpow_pos_of_pos (by positivity) _)
theorem density_one (ξ : V d) : density 1 ξ=w ξ := by simp [density,w,base]

theorem density_dilate {t : ℝ} (ht : 0<t) (ξ : V d) :
    density t ξ=(t^d)⁻¹*w (t⁻¹ • ξ) := by
  have e : base (t⁻¹ • ξ) = (t^2+4*π^2*‖ξ‖^2)/(t^2) := by
    rw [base,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    field_simp
  have P : (t^2)^(-((d+1:ℝ)/2))=(t^d*t)⁻¹ := by
    rw [←rpow_natCast t 2,←rpow_mul ht.le]
    rw [show ((2:ℕ):ℝ)*(-((d+1:ℝ)/2))= -((d+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg ht.le,rpow_natCast,pow_succ]
  rw [w,e,Real.div_rpow (by positivity) (sq_nonneg _),P]
  unfold density
  field_simp

theorem density_kernel {t : ℝ} (ht : 0<t) (x : V d) :
    (∫ ξ : V d,(density t ξ:ℂ)*phase x ξ) = (exp (-(t*‖x‖)):ℂ) := by
  let F (ξ : V d) := (w ξ:ℂ)*phase (t • x) ξ
  have eq (ξ : V d) : (density t ξ:ℂ)*phase x ξ = (t^d)⁻¹ • F (t⁻¹ • ξ) := by
    rw [density_dilate ht]
    simp [F,phase,real_inner_smul_left,real_inner_smul_right,Complex.real_smul,ht.ne',mul_assoc]
  simp_rw [eq,integral_smul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume F ht.le]
  simp [F,kernel_fourier,smul_smul,ht.ne',norm_smul,Real.norm_eq_abs,abs_of_pos ht]

theorem density_integrable {t : ℝ} (ht : 0<t) : Integrable (density (d:=d) t) := by
  apply Integrable.of_integral_ne_zero
  have one := density_kernel ht (0 : V d)
  simp only [phase_zero,mul_one,norm_zero,mul_zero,neg_zero,exp_zero,Complex.ofReal_one,integral_complex_ofReal] at one
  exact (show (∫ ξ : V d,density t ξ)=1 from by exact_mod_cast one).trans_ne one_ne_zero

theorem density_ge {t : ℝ} (ht : 0<t) (small : t≤1) (ξ : V d) :
    t*w ξ ≤ density t ξ := by
  have s : t^2+4*π^2*‖ξ‖^2 ≤ base ξ := by
    unfold base; nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤1+t by linarith)]
  have h := rpow_le_rpow_of_nonpos (by positivity : 0<t^2+4*π^2*‖ξ‖^2) s
    (show -((d+1:ℝ)/2)≤0 by exact neg_nonpos.mpr (by positivity))
  simpa only [w,density,←mul_assoc,mul_comm t (C d)] using
    mul_le_mul_of_nonneg_left h (mul_nonneg ht.le (C_pos d).le)

theorem density_le {t : ℝ} (ht : 0<t) (small : t≤1) (ξ : V d) :
    density t ξ ≤ (t^d)⁻¹*w ξ := by
  rw [density_dilate ht]; apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold w;apply mul_le_mul_of_nonneg_left _ (C_pos d).le
  apply rpow_le_rpow_of_nonpos (base_pos _) _ (neg_nonpos.mpr (by positivity))
  unfold base;gcongr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ ht |>.mpr small)

end MicroscopicWeight
