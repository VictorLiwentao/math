module
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Analytic.CPolynomialDef
@[expose] public section
noncomputable section
namespace FifthDisk
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

def eps : ℝ := 1/1000
def mono (j : ℕ) (b r : ℝ) := r^j*exp (-b*r^2)
def moment (j : ℕ) (b : ℝ) := ∫ r in Ioi (0:ℝ),mono j b r
def amplitude := eps*moment 6 (3/((2:ℕ):ℝ))
def h (z : ℂ) := (z^5).re * exp (-Complex.normSq z)
def gaussian (z : ℂ) := exp (-Complex.normSq z/((2:ℕ):ℝ))/(((2:ℕ):ℝ)*π)
def density (z : ℂ) := gaussian z*(1+eps*h z)
def law := volume.withDensity (fun z : ℂ => ENNReal.ofReal (density z))

theorem moment_int (j : ℕ) {b : ℝ} (hb : 0<b) : IntegrableOn (mono j b) (Ioi 0) := by
  unfold mono
  simpa [Real.rpow_natCast,Real.rpow_two,neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(j:ℝ)) (p:=2) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by norm_num) hb

theorem moment_eval (j : ℕ) {b : ℝ} (hb : 0<b) :
    moment j b=b^(-((j:ℝ)+1)/2)*(1/2)*Gamma (((j:ℝ)+1)/2) := by
  simpa [moment,mono,Real.rpow_natCast,Real.rpow_two] using
    (integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(j:ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hb)

theorem first_moment : moment 1 (1/2)=1 := by
  rw [moment_eval 1 (by norm_num : (0:ℝ)<1/2)]
  norm_num [Real.rpow_neg_one,Real.Gamma_one]
theorem moment6_sq : (moment 6 (3/2))^2=25*π/486 := by
  rw [moment_eval 6 (by norm_num : (0:ℝ)<3/2)]
  have g : Gamma (7/2) = 15/8 * √π := by
    have h1 := Gamma_add_one (by norm_num : (1/2:ℝ)≠0)
    have h2 := Gamma_add_one (by norm_num : (3/2:ℝ)≠0)
    have h3 := Gamma_add_one (by norm_num : (5/2:ℝ)≠0)
    rw [Gamma_one_half_eq] at h1
    norm_num at h1 h2 h3
    linear_combination h3 + 5/2*h2 + 15/4*h1
  have pow : ((3/2:ℝ) ^ (-(7/2):ℝ))^2 = (2/3:ℝ)^7 := by
    rw [←rpow_natCast _ 2,←rpow_mul (by norm_num)];norm_num [Real.rpow_intCast]
  norm_num only [Nat.cast_ofNat] at *
  rw [g,mul_pow,mul_pow,pow,mul_pow,sq_sqrt pi_pos.le]
  ring
theorem amp_le : |amplitude|≤1 := by
  have sq : amplitude^2=π/19440000 := by unfold amplitude eps; norm_num only [Nat.cast_ofNat];rw [mul_pow,moment6_sq];ring
  rw [abs_le]; constructor <;> nlinarith [pi_lt_four,sq_nonneg (amplitude-1),sq_nonneg (amplitude+1)]
theorem exact_fraction : 1/2-amplitude^2/(10*π)=(97199999:ℝ)/194400000 := by
  unfold amplitude eps;norm_num only [Nat.cast_ofNat];rw [mul_pow,moment6_sq];field_simp;ring

theorem power_exp_bound {r : ℝ} (hr : 0≤r) : r^5*exp (-r^2) ≤ 6 := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  by_cases low : r≤1
  · have a : r^5≤1 := pow_le_one₀ hr low
    linarith [one_le_exp (sq_nonneg r)]
  · have b := Real.pow_div_factorial_le_exp (r^2) (sq_nonneg r) 3
    norm_num at b
    have : r^5 ≤ r^5*r := le_mul_of_one_le_right (pow_nonneg hr _) (le_of_not_ge low)
    nlinarith
theorem abs_h (z : ℂ) : |h z| ≤ 6 := by
  rw [h,abs_mul,abs_of_pos (exp_pos _),Complex.normSq_eq_norm_sq]
  apply le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (exp_pos _).le)
  rw [norm_pow]; exact power_exp_bound (norm_nonneg _)
theorem density_pos (z : ℂ) : 0<density z := by
  unfold density gaussian
  apply mul_pos (div_pos (exp_pos _) (by positivity))
  have hr := (abs_le.mp (abs_h z)).1
  unfold eps;linarith
theorem density_analytic (z : ℂ) : AnalyticAt ℝ density z := by
  have normS : AnalyticAt ℝ (fun z : ℂ => Complex.normSq z) z := by
    simp only [Complex.normSq_apply]
    change AnalyticAt ℝ (fun t : ℂ => t.re*t.re+t.im*t.im) _
    exact ((Complex.reCLM.analyticAt _).mul (Complex.reCLM.analyticAt _)).add ((Complex.imCLM.analyticAt _).mul (Complex.imCLM.analyticAt _))
  have power : AnalyticAt ℝ (fun t : ℂ => (t^5).re) z :=
    (Complex.reCLM.analyticAt _).comp ((analyticAt_id (𝕜:=ℝ) (z:=z)).pow 5)
  unfold density gaussian h
  fun_prop (disch := positivity)
theorem density_meas : Measurable density := (continuous_iff_continuousAt.mpr (fun z => (density_analytic z).continuousAt)).measurable

theorem polar_fifth {r t : ℝ} : ((Complex.polarCoord.symm (r,t))^5).re = r^5*cos (5*t) := by
  rw [Complex.polarCoord_symm_apply,mul_pow]
  simp only [←Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin]
  rw [Complex.cos_add_sin_mul_I_pow]
  norm_num only [Nat.cast_ofNat]
  rw [show (5:ℂ)*(t:ℂ)=(↑(5*t):ℂ) by push_cast;ring]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,sub_zero,add_zero]
theorem polar_weight {r t : ℝ} (hr : 0≤r) :
    r*density (Complex.polarCoord.symm (r,t)) =
    (mono 1 (1/2) r + (eps*cos (5*t))*mono 6 (3/2) r)/(2*π) := by
  unfold density gaussian h
  rw [Complex.normSq_eq_norm_sq,Complex.norm_polarCoord_symm,abs_of_nonneg hr,polar_fifth]
  have expmul : exp (-r^2/2)*exp (-r^2) = exp (-(3/2)*r^2) := by rw [←exp_add];congr 1;ring
  unfold mono; rw [show -(1/2)*r^2= -r^2/2 by ring,←expmul];ring

theorem radial_weight_int (t : ℝ) : IntegrableOn (fun r : ℝ => r*density (Complex.polarCoord.symm (r,t))) (Ioi 0) := by
  apply IntegrableOn.congr_fun (((moment_int 1 (by norm_num : (0:ℝ)<1/2)).add ((moment_int 6 (by norm_num : (0:ℝ)<3/2)).const_mul (eps*cos (5*t)))).div_const (2*π)) _ measurableSet_Ioi
  intro r hr;exact (polar_weight hr.le).symm

theorem radial_slice (t : ℝ) : (∫ r in Ioi (0:ℝ),r*density (Complex.polarCoord.symm (r,t))) =
    (1+amplitude*cos (5*t))/(2*π) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => polar_weight (t:=t) hr.le),integral_div,
    integral_add (moment_int 1 (by norm_num)) ((moment_int 6 (by norm_num)).const_mul (eps*cos (5*t))),integral_const_mul]
  change (moment 1 _ + _ * moment 6 _)/(2*π)=_
  rw [first_moment]; unfold amplitude;ring
end FifthDisk
