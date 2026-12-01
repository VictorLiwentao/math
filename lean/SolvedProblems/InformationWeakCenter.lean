module

public import SolvedProblems.InformationTailIntegrals

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open Set MeasureTheory Real Filter InformationFluctuations
open scoped Topology BoundedContinuousFunction

def clip (R : ℝ) (hR : 0≤R) : ℝ→ᵇℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun x=>max (-R) (min x R),continuous_const.max (continuous_id.min continuous_const)⟩ (2*R)
  (fun x y=>by
    change dist (max (-R) (min x R)) (max (-R) (min y R))≤_
    rw [Real.dist_eq,abs_le];constructor <;> grind)

theorem clip_error {R : ℝ} (hR : 0≤R) (x : ℝ) : |x-clip R hR x|=excess R x := by
  change |x-max (-R) (min x R)|=max (|x|-R) 0
  rcases le_or_gt x (-R) with lo|lo
  · rw [min_eq_left (by linarith),max_eq_left lo,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),max_eq_left (by linarith)];ring
  · rcases le_or_gt x R with hi|hi
    · rw [min_eq_left hi,max_eq_right lo.le,sub_self,abs_zero,max_eq_right (by rw [sub_nonpos,abs_le];exact ⟨lo.le,hi⟩)]
    · rw [min_eq_right hi.le,max_eq_right (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),max_eq_left (by linarith)]

theorem mean_clip_error {μ : ProbabilityMeasure ℝ} (int : Integrable id (μ : Measure ℝ)) {R : ℝ} (hR : 0≤R) :
    |(∫x,x ∂(μ : Measure ℝ))-(∫x,clip R hR x ∂(μ : Measure ℝ))| ≤ ∫x,excess R x ∂(μ : Measure ℝ) := by
  rw [←integral_sub (f:=fun x : ℝ=>x) int ((clip R hR).integrable (μ:= (μ : Measure ℝ)))]
  simpa only [clip_error] using (abs_integral_le_integral_abs (μ:= (μ : Measure ℝ)) (f:=fun x=>x-clip R hR x))

theorem limit_excess {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} (weak : Tendsto ν atTop (𝓝 μ))
    (int : ∀n,Integrable id (ν n : Measure ℝ)) {R ε : ℝ} (hR : 0≤R)
    (tail : ∀ᶠ n in atTop,(∫x,excess R x ∂(ν n : Measure ℝ))≤ε) (he : 0≤ε) :
    Integrable id (μ : Measure ℝ) ∧ (∫x,excess R x ∂(μ : Measure ℝ))≤ε := by
  have lim:=lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (excess_continuous R) (fun x=>(excess_bounds hR x).1)
    (fun G hg=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto (G:=G) weak hg)
  have bound : (∫⁻x,ENNReal.ofReal (excess R x) ∂(μ : Measure ℝ))≤ENNReal.ofReal ε := by
    apply lim.trans (liminf_le_of_frequently_le' (tail.mono (fun n hn=>?_)).frequently)
    rw [←ofReal_integral_eq_lintegral_ofReal (excess_integrable (int n) hR) (ae_of_all _ (fun x=>(excess_bounds hR x).1))]
    exact ENNReal.ofReal_le_ofReal hn
  have ie : Integrable (excess R) (μ : Measure ℝ) := by
    refine ⟨(excess_continuous R).measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (excess_bounds hR _).1] using bound.trans_lt ENNReal.ofReal_lt_top
  have ii : Integrable id (μ : Measure ℝ) := by
    apply ((integrable_const R).add ie).mono' measurable_id.aestronglyMeasurable
    filter_upwards with x
    change |x|≤R+max (|x|-R) 0
    linarith [le_max_left (|x|-R) 0]
  rw [←ofReal_integral_eq_lintegral_ofReal ie (ae_of_all _ (fun x=>(excess_bounds hR x).1))] at bound
  exact ⟨ii,(ENNReal.ofReal_le_ofReal_iff he).mp bound⟩

theorem weak_mean_zero {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n)) (int : ∀n,Integrable id (ν n : Measure ℝ))
    (means : Tendsto (fun n=>∫x,x ∂(ν n : Measure ℝ)) atTop (𝓝 0)) :
    Integrable id (μ : Measure ℝ) ∧ (∫x,x ∂(μ : Measure ℝ))=0 := by
  have small {ε : ℝ} (he : 0<ε) := excess_small weak law dens mp int he
  obtain ⟨R,hR,tail⟩:=small zero_lt_one
  refine ⟨(limit_excess weak int hR tail zero_le_one).1,?_⟩
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! positive
  let ε:=|(∫x,x ∂(μ : Measure ℝ))|/3
  have he : 0<ε := by dsimp [ε];positivity
  obtain ⟨K,hK,approx⟩:=small he
  obtain ⟨ii,err⟩:=limit_excess weak int hK approx he.le
  let f:=clip K hK
  have conv:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak f
  have lb := le_of_tendsto (means.sub conv).abs (approx.mono (fun n hn=>(mean_clip_error (int n) hK).trans hn))
  have first: |(∫x,x ∂(μ : Measure ℝ))-(∫x,f x ∂(μ : Measure ℝ))|≤ε := (mean_clip_error ii hK).trans err
  have second : |∫x,f x ∂(μ : Measure ℝ)|≤ε := by simpa using lb
  have triangle:=abs_add_le ((∫x,x ∂(μ : Measure ℝ))-(∫x,f x ∂(μ : Measure ℝ))) (∫x,f x ∂(μ : Measure ℝ))
  rw [sub_add_cancel] at triangle
  dsimp [ε] at first second
  linarith
end InformationDensityLimits
