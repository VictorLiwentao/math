module
public import SolvedProblems.WitsenhausenRelaxation

/-! Uniform Lipschitz control of the observation loss for a bounded decoder, without an optimality hypothesis. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {g : ℝ → ℝ} {R : ℝ}

theorem noise_bound (h : ∀ z, |g z| ≤ R) (t : ℝ) :
    noiseLoss g t ≤ ENNReal.ofReal ((|t|+R)^2) := by
  have e (n : ℝ) : (t - g (t+n))^2 ≤ (|t|+R)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by gcongr; apply h)) _
  apply le_trans (lintegral_mono (μ := normal) (fun n => ENNReal.ofReal_le_ofReal (e n)))
  simp

theorem noise_finite_of_bound (h : ∀ z, |g z| ≤ R) (t : ℝ) : noiseLoss g t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (noise_bound h t)

theorem circle_bound (hr : 64 ≤ R) (hg : Measurable g) (h : ∀ z, |g z| ≤ R)
    {t : ℝ} (ht : |t| ≤ R) {w : ℂ} (hw : w ∈ sphere (t:ℂ) 1) :
    ‖entireLoss 1 1 g w‖ ≤ 16*R^2 := by
  have hp : 0 < R := by linarith
  have he := dist_triangle w (t:ℂ) 0
  rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,mem_sphere.mp hw] at he
  have hi := Complex.abs_im_le_norm (w-(t:ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,←dist_eq_norm,mem_sphere.mp hw] at hi
  have hi' : w.im^2 ≤ 1 := by nlinarith [sq_abs w.im,abs_nonneg w.im]
  have hexp : Real.exp (w.im^2/2) ≤ 2 := by
    apply le_trans (b := Real.exp (1/2))
    · exact Real.exp_le_exp.mpr (by linarith)
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (noise_bound h w.re)
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hn
  have hn' : (noiseLoss g w.re).toReal ≤ (3*R)^2 :=
    hn.trans (pow_le_pow_left₀ (by positivity) (by linarith [Complex.abs_re_le_norm w]) 2)
  have hw' : ‖w‖^2 ≤ (2*R)^2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  have hm := norm_integral_le_integral_norm (μ := volume) (complexDensity g w)
  rw [integral_complex_norm hg (noise_finite_of_bound h)] at hm
  have hh := hm.trans (mul_le_mul hexp (add_le_add hn' hi')
    (add_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (by norm_num))
  simp only [entireLoss,Complex.ofReal_one,one_mul,mul_one,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  rw [norm_pow]
  nlinarith

theorem noise_lipschitz (hr : 64 ≤ R) (hg : Measurable g) (h : ∀ z, |g z| ≤ R)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    (noiseLoss g y).toReal ≤ (noiseLoss g x).toReal + 34*R^2*|y-x| := by
  have hd := entireLoss_differentiable 1 1 hg (noise_finite_of_bound h)
  obtain ⟨hd',he⟩ := real_derivative hd (entireLoss_real _ _ hg)
  have hl : |normalized 1 1 g y - normalized 1 1 g x| ≤ 16*R^2*|y-x| := by
    rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
    apply (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hd' t) _ (abs_le.mp hx) (abs_le.mp hy)
    intro t ht
    rw [←Complex.norm_real,←he]
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ) < 1) hd.diffContOnCl
      (fun _ hw => circle_bound hr hg h (abs_le.mpr ht) hw)).trans (by rw [div_one])
  have hsq : x^2-y^2 ≤ 2*R^2*|y-x| := by
    rw [sq_sub_sq]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm x y]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by nlinarith)) (abs_nonneg _)
  unfold normalized at hl
  linarith [(abs_le.mp hl).2]

end Witsenhausen.Score.Search
