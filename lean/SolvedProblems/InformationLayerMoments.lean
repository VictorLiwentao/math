module

public import SolvedProblems.InformationGammaComparison
public import SolvedProblems.InformationSourceMeans
public import SolvedProblems.InformationTailIntegrals

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory Real Set Filter ProbabilityTheory InformationFluctuations InformationDensityLimits
open scoped Topology ENNReal

theorem exp_second_integrable {c : ℝ} (hc : 0<c) : Integrable (fun x : ℝ=>x^2*exp (-c*|x|)) := by
  have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=2) (by norm_num) (by norm_num) hc
  have pos : IntegrableOn (fun x : ℝ=>x^2*exp (-c*|x|)) (Ioi 0) := by
    refine (show IntegrableOn (fun x : ℝ=>x^2*exp (-c*x)) (Ioi 0) from by simpa using h).congr_fun ?_ measurableSet_Ioi
    intro x hx;simp [abs_of_pos hx]
  rw [←integrableOn_univ,←@Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,pos⟩
  rw [←(Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def,neg_preimage,neg_Iio] using pos

theorem second_of_density {p : ℝ→ℝ} (mp : Measurable p) (d : Density p) [IsProbabilityMeasure (densityMeasure p)] :
    MemLp id 2 (densityMeasure p) := by
  let μ:ProbabilityMeasure ℝ:=⟨densityMeasure p,inferInstance⟩
  obtain ⟨A,K,c,hA,hK,hc,ev⟩:=weak_uniform_tails (ν:=fun _=>μ) (μ:=μ) tendsto_const_nhds
    (fun _=>rfl) (fun _=>d) (fun _=>mp)
  obtain ⟨_,tail⟩:=ev.exists
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  rw [density_integrable mp d.nonneg]
  have bound := (d.integrable.mul_const (A^2)).add ((exp_second_integrable hc).const_mul K)
  apply bound.mono' (by fun_prop)
  filter_upwards with x
  change ‖p x*x^2‖≤p x*A^2+K*(x^2*exp (-c*|x|))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.nonneg _) (sq_nonneg _))]
  by_cases small:|x|≤A
  · have z : x^2≤A^2 := by nlinarith [sq_abs x,mul_nonneg (sub_nonneg.mpr small) (show 0≤A+|x| by positivity)]
    exact (mul_le_mul_of_nonneg_left z (d.nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  · have t:=mul_le_mul_of_nonneg_right (tail x (lt_of_not_ge small)) (sq_nonneg x)
    have z:=mul_nonneg (d.nonneg x) (sq_nonneg A)
    nlinarith only [t,z]

theorem sourceFinite (n : ℕ) : Module.Finite ℝ (Space n) := inferInstance
theorem sourceBorel (n : ℕ) : BorelSpace (Space n) := inferInstance
attribute [local instance 2000] sourceFinite sourceBorel

variable {n : ℕ}
def layer (s : InformationSource n) := ((densityMeasure s.density).prod exponentialLaw).map (fun z=>information s.density z.1+z.2)
def layerDensity (s : InformationSource n) (x : ℝ) := exp (-x)*s.levelVol x
theorem layer_meas (s : InformationSource n) : Measurable (layerDensity s) :=
  measurable_id.neg.exp.mul s.level_measurable.ennreal_toReal
theorem layer_nonneg (s : InformationSource n) (x : ℝ) : 0≤layerDensity s x := mul_nonneg (exp_pos _).le measureReal_nonneg

theorem layer_eq_density (s : InformationSource n) : layer s=densityMeasure (layerDensity s) := by
  rw [layer,smoothed_information s.measurable s.nonnegative,densityMeasure]
  congr 1;funext x;change _=ENNReal.ofReal _
  rw [layerDensity,ENNReal.ofReal_mul (exp_pos _).le,InformationSource.levelVol,Measure.real,ENNReal.ofReal_toReal (s.level_finite _)]

instance layer_prob (s : InformationSource n) : IsProbabilityMeasure (layer s) := by
  letI:=s.probability;letI:=exp_prob
  exact (Measure.isProbabilityMeasure_map_iff (f:=fun z : Space n×ℝ=>information s.density z.1+z.2) ((s.measurable.log.neg.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance

theorem layerLp (s : InformationSource n) : MemLp id 2 (layer s) := by
  let r:=sqrt (dim n)
  have hr : 0<r:=Real.sqrt_pos.mpr (by unfold dim;positivity)
  let N:=fun x : ℝ=>r⁻¹*(x-s.entropy)
  have mN : Measurable N:=measurable_const.mul (measurable_id.sub measurable_const)
  have law : (layer s).map N=densityMeasure s.smoothedDensity := by
    rw [layer_eq_density,densityMeasure,affine_density_image s.entropy hr (layer_meas s).real_toNNReal.coe_nnreal_ennreal]
    congr 1;funext z;change ENNReal.ofReal r*ENNReal.ofReal (layerDensity s (s.entropy+r*z))=ENNReal.ofReal _
    rw [←ENNReal.ofReal_mul hr.le];congr 1;unfold layerDensity InformationSource.smoothedDensity InformationSource.levelArg;ring
  haveI : IsProbabilityMeasure (densityMeasure s.smoothedDensity) := law ▸ (Measure.isProbabilityMeasure_map_iff mN.aemeasurable).mpr (layer_prob s)
  have lp:=second_of_density s.smoothed_measurable s.smoothed_is_density
  rw [←law] at lp
  have U : MemLp N 2 (layer s) := (memLp_map_measure_iff measurable_id.aestronglyMeasurable mN.aemeasurable).mp lp
  apply MemLp.ae_eq ?_ ((U.const_mul r).add (memLp_const s.entropy))
  filter_upwards with x;change r*(r⁻¹*(x-s.entropy))+s.entropy=x;field_simp;ring

theorem layer_variance (s : InformationSource n) : variance id (layer s)=variance (information s.density) (densityMeasure s.density)+1 := by
  letI:=s.probability;letI:=exp_prob
  let I:=information s.density
  let P:= (densityMeasure s.density).prod exponentialLaw
  have mi : Measurable I := s.measurable.log.neg
  have ms : Measurable (fun z : Space n×ℝ=>I z.1+z.2):=(mi.comp measurable_fst).add measurable_snd
  have exp2 : MemLp id 2 exponentialLaw := exponential_erlang ▸ (erlang_stats 0).1
  have total : MemLp (fun z : Space n×ℝ=>I z.1+z.2) 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable ms.aemeasurable).mp (layerLp s)
  have first : MemLp (fun z : Space n×ℝ=>I z.1) 2 P := MemLp.ae_eq (ae_of_all _ (fun z=>by change (I z.1+z.2)-z.2=I z.1;ring)) (total.sub (exp2.comp_snd _))
  have lp : MemLp I 2 (densityMeasure s.density) := by
    have z : MemLp I 2 (P.map Prod.fst) := (memLp_map_measure_iff mi.aestronglyMeasurable measurable_fst.aemeasurable).mpr first
    simpa [P] using z
  rw [layer,variance_map measurable_id.aemeasurable ms.aemeasurable]
  change variance (fun z : Space n×ℝ=>I z.1+id z.2) P=_
  rw [variance_add_prod lp exp2,exponential_erlang,(erlang_stats 0).2.2];simp [I]

end InformationTransport
