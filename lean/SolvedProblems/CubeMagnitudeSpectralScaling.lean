module
public import SolvedProblems.CubeMagnitudeDomain
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
@[expose] public section
noncomputable section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped SchwartzMap FourierTransform RealInnerProductSpace Topology
def stretch (f : SchwartzMap V ℂ) {t : ℝ} (ht : t≠0) : SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ V t⁻¹ (inv_ne_zero ht)).toContinuousLinearEquiv) f

theorem stretch_apply (f : SchwartzMap V ℂ) {t : ℝ} (ht : t≠0) (x : V) :
    stretch f ht x=f (t⁻¹ • x) := rfl

theorem ratios_stretch {S : Set V} {t : ℝ} (ht : 0<t) :
    ratios S t ⊆ ratios ((t • ·) '' S) 1 := by
  rintro r (hr|⟨n,p,a,hS,ha,hp,hr⟩)
  · exact Or.inl hr
  have ev : energy (fun i j => exp (-(1*dist (t • p i) (t • p j)))) a =
      energy (fun i j => exp (-(t*dist (p i) (p j)))) a := by
    simp [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
  exact Or.inr ⟨n,fun i => t • p i,a,fun i => ⟨p i,hS i,rfl⟩,ha,ev ▸ hp,ev ▸ hr⟩

theorem fourier_stretch (f : SchwartzMap V ℂ) {t : ℝ} (ht : 0<t) (ξ : V) :
    𝓕 (stretch f ht.ne') ξ=t^4 • 𝓕 f (t • ξ) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
  let F (v : V) := 𝐞 (-⟪v,t • ξ⟫) • f v
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) F ht.le
  convert h using 1
  · apply integral_congr_ae;apply ae_of_all;intro x
    simp [F,stretch_apply,real_inner_smul_left,real_inner_smul_right,ht.ne']
  · simp [F,V]

def weight (x : V) : ℝ := (1+4*π^2*‖x‖^2)^((5:ℝ)/2)
def spectral (f : SchwartzMap V ℂ) : ℝ := ∫ ξ,weight ξ*‖𝓕 f ξ‖^2
def scaledSpectral (f : SchwartzMap V ℂ) (t : ℝ) : ℝ :=
  ∫ ξ,weight (t⁻¹ • ξ)*‖𝓕 f ξ‖^2

theorem stretch_spectral (f : SchwartzMap V ℂ) {t : ℝ} (ht : 0<t) :
    spectral (stretch f ht.ne') = t^4 * scaledSpectral f t := by
  let F (z : V) := weight (t⁻¹ • z)*‖𝓕 f z‖^2
  have sub := Measure.integral_comp_smul_of_nonneg (volume : Measure V) F t (hR := ht.le)
  calc
    spectral (stretch f ht.ne') = ∫ ξ,(t^4)^2*F (t • ξ) := by
      unfold spectral;apply integral_congr_ae;apply ae_of_all;intro x
      simp [fourier_stretch f ht,F,smul_smul,ht.ne',Real.norm_eq_abs,abs_of_nonneg ht.le]
      ring
    _ = t^4 * scaledSpectral f t := by
      rw [integral_const_mul,sub]
      simp [V,scaledSpectral,F,smul_eq_mul]
      field_simp

theorem weighted_norm_integrable (f : SchwartzMap V ℂ) :
    Integrable (fun ξ => (1+4*π^2*‖ξ‖^2)^3*‖f ξ‖^2) := by
  let a : ℝ := 4*π^2
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have h := (f.integrable_pow_mul volume 0).add
    (((f.integrable_pow_mul volume 2).const_mul (3*a)).add
      (((f.integrable_pow_mul volume 4).const_mul (3*a^2)).add
        ((f.integrable_pow_mul volume 6).const_mul (a^3))))
  apply (h.const_mul C).mono' (by fun_prop)
  apply ae_of_all;intro ξ
  change |(1+a*‖ξ‖^2)^3*‖f ξ‖^2| ≤ _
  rw [abs_of_nonneg (by dsimp [a];positivity)]
  have B := SchwartzMap.norm_le_seminorm ℝ f ξ
  have N : 0≤1+a*‖ξ‖^2 := by dsimp [a];positivity
  change _ ≤ C*(‖ξ‖^0*‖f ξ‖+(3*a*(‖ξ‖^2*‖f ξ‖)+(3*a^2*(‖ξ‖^4*‖f ξ‖)+a^3*(‖ξ‖^6*‖f ξ‖))))
  calc
    _ ≤ (1+a*‖ξ‖^2)^3*(C*‖f ξ‖) := by
      rw [sq (‖f ξ‖)];gcongr
    _ = _ := by ring

theorem scaledSpectral_limit (f : SchwartzMap V ℂ) :
    Tendsto (scaledSpectral f) atTop (𝓝 (∫ x,‖f x‖^2)) := by
  rw [←SchwartzMap.integral_norm_sq_fourier f]
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ : V => (1+4*π^2*‖ξ‖^2)^3*‖𝓕 f ξ‖^2)
  · apply Eventually.of_forall;intro t;unfold weight;fun_prop
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    apply ae_of_all;intro ξ
    have non : 0≤1+4*π^2*‖t⁻¹ • ξ‖^2 := by positivity
    change |(1+4*π^2*‖t⁻¹ • ξ‖^2)^((5:ℝ)/2)*‖𝓕 f ξ‖^2|≤_
    rw [abs_of_nonneg (mul_nonneg (rpow_nonneg non _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have tpos : 0<t := by linarith
    have small : ‖t⁻¹ • ξ‖≤‖ξ‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tpos)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)
    calc
      _ ≤ (1+4*π^2*‖ξ‖^2)^((5:ℝ)/2) := by gcongr
      _ ≤ (1+4*π^2*‖ξ‖^2)^(3:ℝ) := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by norm_num)
      _ = _ := by norm_num
  · exact weighted_norm_integrable (𝓕 f)
  · apply ae_of_all;intro ξ
    have lim : Tendsto (fun t : ℝ => t⁻¹ • ξ) atTop (𝓝 (0:V)) := by
      simpa only [zero_smul] using ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).smul_const ξ)
    have W : Continuous weight := by unfold weight;fun_prop
    simpa [weight] using (W.continuousAt.tendsto.comp lim).mul_const (‖𝓕 f ξ‖^2)
end CubeMagnitude
