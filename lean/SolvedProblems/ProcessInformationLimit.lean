module

public import SolvedProblems.ProcessInformationConvolution

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

theorem boundedLaw_variance : variance id boundedLaw=latentVariance/128 := by
  rw [boundedLaw,variance_id_map boundedPart_meas.aemeasurable]
  unfold boundedPart
  rw [variance_const_mul,variance_sub_const (X:=fun x:ℝ=>x) measurable_id.aestronglyMeasurable]
  rw [div_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))];unfold latentVariance;ring <;> rfl

theorem boundedLaw_compact : ∃C:ℝ,∀ᵐu ∂boundedLaw,|u|≤C := by
  refine ⟨sqrt 2/16*(1+|∫z,z ∂latent|),?_⟩
  rw [boundedLaw,ae_map_iff boundedPart_meas.aemeasurable (measurableSet_le (show Measurable (fun x:ℝ=>|x|) from continuous_abs.measurable) measurable_const)]
  filter_upwards [latent_support] with z hz
  unfold boundedPart;rw [abs_mul,abs_of_nonneg (by positivity : 0≤sqrt 2/16)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [abs_le.mpr hz])) (by positivity)

theorem gaussianVariance_pos : 0<gaussianVariance := by
  change 0<1-signalVariance
  apply tsub_pos_of_lt
  change latentVariance/128<1;linarith [latentVariance_le]

theorem boundedLaw_mean : (∫u,u ∂boundedLaw)=0 := by
  rw [boundedLaw,integral_map (f:=fun x:ℝ=>x) boundedPart_meas.aemeasurable measurable_id.aestronglyMeasurable]
  unfold boundedPart
  rw [integral_const_mul,integral_sub (f:=fun x:ℝ=>x) (g:=fun _:ℝ=>∫z,z ∂latent) (latent_lp.integrable (by norm_num)) (integrable_const _)];simp

theorem boundedLaw_lp : MemLp id 2 boundedLaw := by
  obtain ⟨C,hC⟩:=boundedLaw_compact
  exact MemLp.of_bound measurable_id.aestronglyMeasurable C hC

theorem limit_moments : (∫u,u ∂(limitLaw:Measure ℝ))=0 ∧ variance id (limitLaw:Measure ℝ)=1 := by
  let γ:=gaussianReal 0 gaussianVariance
  have lp : MemLp id 2 γ:=memLp_id_gaussianReal' 2 (by norm_num)
  have ma : Measurable (fun p:ℝ×ℝ=>p.1+p.2) := measurable_fst.add measurable_snd
  change (∫u,u ∂(boundedLaw.prod γ).map (fun p:ℝ×ℝ=>p.1+p.2))=0 ∧ _ 
  constructor
  · rw [integral_map (f:=fun x:ℝ=>x) ma.aemeasurable measurable_id.aestronglyMeasurable,
      integral_add (f:=fun p:ℝ×ℝ=>p.1) (g:=fun p:ℝ×ℝ=>p.2) ((boundedLaw_lp.integrable (by norm_num)).comp_fst γ) ((lp.integrable (by norm_num)).comp_snd boundedLaw),
      integral_fun_fst (fun x:ℝ=>x),integral_fun_snd (fun x:ℝ=>x),boundedLaw_mean];simp [γ]
  · change variance id ((boundedLaw.prod γ).map (fun p:ℝ×ℝ=>p.1+p.2))=1
    rw [variance_id_map ma.aemeasurable]
    change variance (fun p:ℝ×ℝ=>id p.1+id p.2) (boundedLaw.prod γ)=1
    rw [variance_add_prod boundedLaw_lp lp,boundedLaw_variance,variance_id_gaussianReal]
    exact congrArg (fun t:ℝ≥0=>(t:ℝ)) variances_add

theorem limit_not_gaussian (a:ℝ) (v:ℝ≥0) : (limitLaw:Measure ℝ)≠gaussianReal a v := by
  intro e
  obtain ⟨hm,hv⟩:=limit_moments
  rw [e,integral_id_gaussianReal] at hm
  rw [e,variance_id_gaussianReal] at hv
  have vv:v=1:=by exact_mod_cast hv
  exact limit_nonGaussian (by simpa [hm,vv] using e)

end ProcessInformation
