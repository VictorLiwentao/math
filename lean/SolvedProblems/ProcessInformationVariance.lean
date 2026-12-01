module

public import SolvedProblems.ProcessInformationLatent

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal

theorem mean_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ→ℝ} {C : ℝ}
    (mf : Measurable f) (bd : ∀ᵐz ∂μ, |f z|≤C) : |∫z,f z ∂μ|≤C := by
  have i := MemLp.of_bound (p:= (1:ℝ≥0∞)) mf.aestronglyMeasurable C bd
  have A := norm_integral_le_integral_norm (μ:=μ) f
  have Q := integral_mono_ae (memLp_one_iff_integrable.mp i).norm (integrable_const C) bd
  simpa [Real.norm_eq_abs] using A.trans Q

theorem variance_approx {m j : ℕ} (hm : 0<m) (hj : j≤m) :
    |variance (energy m j) latent - (slope m j)^2*latentVariance|≤4*slope m j+2 := by
  let T := slope m j
  let U := energy m j
  let V := fun z : ℝ => T*z
  have t0 : 0≤T := slope_nonneg hm _
  have u_m : Measurable U := energy_meas .. 
  have v_m : Measurable V := measurable_const.mul measurable_id
  have u_lp : MemLp U 2 latent := energy_lp hm hj
  have v_lp : MemLp V 2 latent := latent_lp.const_mul T
  have vb : ∀ᵐ z ∂latent,|V z|≤T := latent_support.mono fun z hz => by
    dsimp [V];rw [abs_mul,abs_of_nonneg t0]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hz : |z|≤1) t0
  have ub : ∀ᵐ z ∂latent,|U z|≤1+T := latent_support.mono fun _ hz => energy_bound hm hj hz
  have err : ∀ᵐ z ∂latent, |U z-V z|≤1 := latent_support.mono fun _ hz => energy_approx hm hj hz
  have diff {x y:ℝ} (xy:|x-y|≤1) (by' : |y|≤T) (bx : |x|≤1+T) : |x^2-y^2|≤1+2*T := by
    rw [sq_sub_sq,abs_mul]
    have b := (abs_add_le x y).trans (add_le_add bx by')
    nlinarith [mul_le_mul_of_nonneg_right xy (abs_nonneg (x+y))]
  have hmean : |(∫z,U z ∂latent)-(∫z,V z ∂latent)|≤1 := by
    rw [←integral_sub (u_lp.integrable (by norm_num)) (v_lp.integrable (by norm_num))]
    exact mean_abs_le (u_m.sub v_m) err
  have hm2 := diff hmean (mean_abs_le v_m vb) (mean_abs_le u_m ub)
  have he2 : |(∫z,(U z)^2 ∂latent)-(∫z,(V z)^2 ∂latent)|≤1+2*T := by
    rw [←integral_sub u_lp.integrable_sq v_lp.integrable_sq]
    exact mean_abs_le ((u_m.pow_const 2).sub (v_m.pow_const 2)) (by
      filter_upwards [err,vb,ub] with z he hv hu;exact diff he hv hu)
  have vv : variance V latent=T^2*latentVariance := by
    simpa [V,latentVariance] using (variance_const_mul (μ:=latent) (X:=id) T)
  change |variance U latent - T^2*latentVariance| ≤ 4*T+2
  rw [←vv,variance_eq_sub u_lp,variance_eq_sub v_lp]
  change |((∫z,(U z)^2 ∂latent)-(∫z,U z ∂latent)^2)-((∫z,(V z)^2 ∂latent)-(∫z,V z ∂latent)^2)|≤_
  rw [show ((∫z,(U z)^2 ∂latent)-(∫z,U z ∂latent)^2)-((∫z,(V z)^2 ∂latent)-(∫z,V z ∂latent)^2) =
    ((∫z,(U z)^2 ∂latent)-(∫z,(V z)^2 ∂latent))-((∫z,U z ∂latent)^2-(∫z,V z ∂latent)^2) by ring]
  exact (abs_sub _ _).trans (by linarith)

end ProcessInformation
