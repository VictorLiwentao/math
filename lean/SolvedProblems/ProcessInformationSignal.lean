module

public import SolvedProblems.ProcessInformationNoiseCLT
public import SolvedProblems.ProcessInformationVariance

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

def stretch (m:ℕ) := sqrt 2/sqrt m
def signal (m:ℕ) (z:ℝ) := stretch m*(energy m m z-∫x,energy m m x ∂latent)
def signalLaw (m:ℕ) := lawOf latent (signal m)
def noise (m:ℕ) (w:Fin m→ℝ) := stretch m*(noiseSum m w-count m m)
def gaussianLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 gaussianVariance,inferInstance⟩
theorem stretch_pos {m:ℕ} (hm:0<m) : 0<stretch m := by unfold stretch;positivity
theorem stretch_zero : Tendsto stretch atTop (𝓝 0) := by
  have h:=Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold stretch
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul (sqrt 2)
theorem scaled_slope {m:ℕ} (hm:0<m) : stretch m*slope m m=sqrt 2/16 := by
  dsimp [stretch,slope,amp];have M:0<sqrt (m:ℝ):=by positivity
  field_simp; nlinarith [Real.sq_sqrt (show 0≤(m:ℝ) by positivity)]

theorem signal_clt : Tendsto signalLaw atTop (𝓝 (lawOf latent boundedPart)) := by
  apply (tendstoInDistribution_of_ae_tendsto (μ':=latent) (l:=atTop) (Z:=boundedPart) (X:=signal) (fun m=>
    (measurable_const.mul ((energy_meas m m).sub_const _)).aemeasurable) boundedPart_meas.aemeasurable _).tendsto
  filter_upwards [latent_support] with z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ (by simpa using stretch_zero.mul_const 2)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp:=stretch_pos hm
  let a:=slope m m
  have i:=energy_lp hm le_rfl
  have g : Integrable (fun t:ℝ=>a*t) latent := (latent_lp.integrable (by norm_num)).const_mul _
  have A : |(∫ t,energy m m t ∂latent)-a*(∫t,t ∂latent)|≤1 := by
    rw [←integral_const_mul,←integral_sub (i.integrable (by norm_num)) g]
    exact mean_abs_le ((energy_meas ..).sub (measurable_const.mul measurable_id)) (latent_support.mono fun _ h=>energy_approx hm le_rfl h)
  rw [Real.dist_eq]
  have eq : signal m z-boundedPart z=stretch m*((energy m m z-a*z)-((∫t,energy m m t ∂latent)-a*(∫t,t ∂latent))) := by
    unfold signal boundedPart;rw [←scaled_slope hm];dsimp [a];ring
  rw [eq,abs_mul,abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (abs_sub _ _).trans (by linarith [energy_approx (j:=m) hm le_rfl hz])

theorem sum_residue (m:ℕ) (w:Fin m→ℝ) : (∑i:Fin m,residue m i (w i))=noiseSum m w-count m m := by
  rw [←count_fin (m:=m) le_rfl,noiseSum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _;by_cases h:active m i <;> simp [residue,noiseEnergy,h]

theorem noise_clt : Tendsto (fun m=>lawOf (noises m m) (noise m)) atTop (𝓝 gaussianLaw) := by
  let b (m:ℕ) := sqrt (2*((count m m:ℝ)/m))
  let B:=sqrt (2*noiseFrac)
  have bconv : Tendsto b atTop (𝓝 B) := by
    simpa [b,B,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (count_ratio.const_mul 2)
  have h:=weak_scale bconv noise_std_CLT
  have gl : gaussianUnit.map (B*·)=gaussianLaw := by
    apply Subtype.ext
    change (gaussianReal 0 1).map _=gaussianReal 0 gaussianVariance
    rw [gaussianReal_map_const_mul];congr 1
    · ring
    · apply NNReal.eq
      change B^2*1=(gaussianVariance:ℝ)
      rw [mul_one,show B^2=2*noiseFrac from Real.sq_sqrt (mul_nonneg (by norm_num) noiseFrac_pos.le)]
      have vv:=congrArg (fun t:ℝ≥0=>(t:ℝ)) variances_add
      change latentVariance/128+(gaussianVariance:ℝ)=1 at vv
      unfold noiseFrac signalFrac;linarith
  rw [gl] at h
  apply h.congr' 
  filter_upwards [eventually_gt_atTop 0,count_grows.eventually_gt_atTop 0] with m hm hn
  apply Subtype.ext
  change ((noises m m).map _).map _=(noises m m).map _
  have mf : Measurable (fun w:Fin m→ℝ =>(sqrt (count m m))⁻¹*∑i:Fin m,residue m i (w i)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _=>(residue_meas m i).comp (measurable_pi_apply i))
  rw [Measure.map_map (measurable_const_mul _) mf]
  congr 1;funext w
  dsimp [noise,Function.comp_def, b, stretch];rw [sum_residue,Real.sqrt_mul (by norm_num),Real.sqrt_div (by positivity)]
  have p : sqrt (count m m:ℝ)≠0 := by positivity
  by_cases z:sqrt (m:ℝ)=0
  · simp [z]
  · field_simp

end ProcessInformation
