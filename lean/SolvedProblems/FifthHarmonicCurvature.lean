module
public import SolvedProblems.FifthHarmonicRadial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
noncomputable section
namespace FifthDisk
open Real
def line (z v : ℂ) (t : ℝ) := z + (t:ℂ)*v
def q₁ (w v : ℂ) := 2 * ((star w)*v).re
def q₂ (v : ℂ) := 2*‖v‖^2
def p₁ (w v : ℂ) := (5*w^4*v).re
def p₂ (w v : ℂ) := (20*w^3*v^2).re
def h₁ (w v : ℂ) := (p₁ w v - (w^5).re*q₁ w v)*exp (-Complex.normSq w)
def h₂ (w v : ℂ) := (p₂ w v-2*p₁ w v*q₁ w v+(w^5).re*((q₁ w v)^2-q₂ v))*exp (-Complex.normSq w)
theorem line_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (line z v) v t := by
  unfold line
  convert ((hasDerivAt_id t).ofReal_comp.mul_const v).const_add z using 1 <;> simp
theorem line_re_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (line z v u).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (line_deriv z v t)
theorem line_im_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (line z v u).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (line_deriv z v t)
theorem q_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => Complex.normSq (line z v u)) (q₁ (line z v t) v) t := by
  have a := line_re_deriv z v t
  have b := line_im_deriv z v t
  convert (a.mul a).add (b.mul b) using 1
  · rfl
  · simp [q₁,Complex.mul_re];ring
theorem q₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => q₁ (line z v u) v) (q₂ v) t := by
  have a := line_re_deriv z v t
  have b := line_im_deriv z v t
  unfold q₁
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  convert ((a.mul_const v.re).add (b.mul_const v.im)).const_mul 2 using 1
  rw [q₂,←Complex.normSq_eq_norm_sq];rfl
theorem p_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => ((line z v u)^5).re) (p₁ (line z v t) v) t := by
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
  convert (line_deriv z v t).pow 5 using 1 <;> norm_num [p₁] <;> ring
theorem p₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => p₁ (line z v u) v) (p₂ (line z v t) v) t := by
  unfold p₁ p₂
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
  convert (((line_deriv z v t).pow 4).const_mul 5).mul_const v using 1 <;> norm_num <;> ring
theorem h_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => h (line z v u)) (h₁ (line z v t) v) t := by
  convert (p_deriv z v t).mul (q_deriv z v t).neg.exp using 1
  · rfl
  · unfold h₁;simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply];ring
theorem h₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => h₁ (line z v u) v) (h₂ (line z v t) v) t := by
  convert ((p₁_deriv z v t).sub ((p_deriv z v t).mul (q₁_deriv z v t))).mul (q_deriv z v t).neg.exp using 1
  · rfl
  · unfold h₂;simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply];ring

theorem radial_mono_bound {r : ℝ} (hr : 0≤r) (n : ℕ) :
    r^(2*n+1) * exp (-r^2) ≤ (n+1).factorial := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  by_cases low : r ≤ 1
  · have a := pow_le_one₀ hr (n:=2*n+1) low
    exact a.trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n+1)) (one_le_exp (sq_nonneg _)))
  · have a := Real.pow_div_factorial_le_exp (r^2) (sq_nonneg r) (n+1)
    rw [div_le_iff₀ (by positivity)] at a
    rw [←pow_mul,show 2*(n+1)=2*n+1+1 by omega,pow_succ] at a
    exact (le_mul_of_one_le_right (pow_nonneg hr _) (le_of_not_ge low)).trans (by simpa [mul_comm] using a)

theorem h₂_bound (w v : ℂ) : |h₂ w v|≤268*‖v‖^2 := by
  let r := ‖w‖
  let s := ‖v‖
  have hp : |(w^5).re|≤r^5 := by rw [←norm_pow];exact Complex.abs_re_le_norm _
  have h₁p : |p₁ w v| ≤ 5*r^4*s := by
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_mul,norm_pow];norm_num [r,s]
  have h₂p : |p₂ w v| ≤ 20*r^3*s^2 := by
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_mul,norm_pow,norm_pow];norm_num [r,s]
  have hq : |q₁ w v|≤2*r*s := by
    rw [q₁,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [r,s,norm_mul] using Complex.abs_re_le_norm ((star w)*v)
  have q₀ : 0≤q₂ v := by unfold q₂;positivity
  have a : |2*p₁ w v*q₁ w v| ≤ 2*(5*r^4*s)*(2*r*s) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  have b : |(q₁ w v)^2 - q₂ v| ≤ (2*r*s)^2+2*s^2 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_of_nonneg q₀]
    unfold q₂
    gcongr
  have c : |(w^5).re*((q₁ w v)^2-q₂ v)|≤r^5*((2*r*s)^2+2*s^2) := by
    rw [abs_mul];gcongr
  have d := abs_add_le (p₂ w v-2*p₁ w v*q₁ w v) ((w^5).re*((q₁ w v)^2-q₂ v))
  have e := abs_sub (p₂ w v) (2*p₁ w v*q₁ w v)
  have bnd : |p₂ w v-2*p₁ w v*q₁ w v+(w^5).re*((q₁ w v)^2-q₂ v)| ≤ (20*r^3+22*r^5+4*r^7)*s^2 := by linarith
  have r₃ := radial_mono_bound (norm_nonneg w) 1
  have r₅ := radial_mono_bound (norm_nonneg w) 2
  have r₇ := radial_mono_bound (norm_nonneg w) 3
  change r^3 * exp (-r^2) ≤ _ at r₃
  change r^5 * exp (-r^2) ≤ _ at r₅
  change r^7 * exp (-r^2) ≤ _ at r₇
  norm_num [Nat.factorial] at r₃ r₅ r₇
  unfold h₂
  rw [abs_mul,abs_of_pos (exp_pos _),Complex.normSq_eq_norm_sq]
  apply (mul_le_mul_of_nonneg_right bnd (exp_pos _).le).trans
  change _*exp (-r^2) ≤ 268*s^2
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
  linarith

def logSlope (w v : ℂ) := -(q₁ w v)/2 + eps*h₁ w v/(1+eps*h w)
def logCurvature (w v : ℂ) := -‖v‖^2 + eps*h₂ w v/(1+eps*h w) - (eps*h₁ w v/(1+eps*h w))^2
theorem factor_pos (w : ℂ) : 0 < 1+eps*h w := by
  have := (abs_le.mp (abs_h w)).1
  unfold eps;linarith
theorem log_split (w : ℂ) : log (density w)= -Complex.normSq w/2-log (2*π)+log (1+eps*h w) := by
  rw [density,log_mul (by unfold gaussian;positivity) (factor_pos w).ne',gaussian,log_div (exp_pos _).ne' (by positivity),log_exp];norm_num
theorem log_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => log (density (line z v u))) (logSlope (line z v t) v) t := by
  simp only [log_split]
  exact ((((q_deriv z v t).neg.div_const 2).sub_const _).add
    ((((h_deriv z v t).const_mul eps).const_add 1).log (factor_pos _).ne'))
theorem logSlope_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => logSlope (line z v u) v) (logCurvature (line z v t) v) t := by
  convert ((q₁_deriv z v t).neg.div_const 2).add (((h₁_deriv z v t).const_mul eps).div
    (((h_deriv z v t).const_mul eps).const_add 1) (factor_pos _).ne') using 1
  · rfl
  · unfold logCurvature q₂
    field_simp [(factor_pos _).ne'];ring

/-- The Hessian of the actual logarithmic density has curvature at most −1/2 along each unit line. -/
theorem strong_log_concavity (z v : ℂ) (t : ℝ) :
    deriv (deriv (fun u => log (density (line z v u)))) t ≤ -(1/2)*‖v‖^2 := by
  rw [show deriv (fun u => log (density (line z v u))) = (fun u => logSlope (line z v u) v) from funext (fun u => (log_deriv z v u).deriv),
    (logSlope_deriv z v t).deriv]
  have h0 := (abs_le.mp (abs_h (line z v t))).1
  have h2 := (abs_le.mp (h₂_bound (line z v t) v)).2
  have a : eps*h₂ (line z v t) v /(1+eps*h (line z v t)) ≤ (1/2)*‖v‖^2 := by
    rw [div_le_iff₀ (factor_pos _)]
    unfold eps
    nlinarith [mul_nonneg (sq_nonneg ‖v‖) (show 0≤h (line z v t)+6 by linarith)]
  unfold logCurvature
  linarith [sq_nonneg (eps*h₁ (line z v t) v / (1+eps*h (line z v t)))]
end FifthDisk
