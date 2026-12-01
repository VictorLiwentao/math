module

public import SolvedProblems.InformationProfileBodies

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
variable {n : ℕ}

def profileDensity (n : ℕ) (s : Set ℝ) (w : ℝ→ℝ) (q c : ℝ) : Space n → ℝ :=
  (profileBody n s w).indicator (fun x => exp (-(q*firstCoord x))/c)
def profileMarginal (n : ℕ) (s : Set ℝ) (w : ℝ→ℝ) (q c : ℝ) : ℝ → ℝ :=
  s.indicator (fun z => exp (-(q*z))*(max (w z) 0)^n/c)

theorem weighted_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {g : α→β} (hg : Measurable g) {f : β→ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext1 s hs; rw [Measure.map_apply hg hs,withDensity_apply _ (hg hs),withDensity_apply _ hs,setLIntegral_map hs hf hg]
  rfl

theorem profile_law {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ → ℝ} (hw : Measurable w)
    (q : ℝ) {c : ℝ} (hc : 0<c) :
    (densityMeasure (profileDensity n s w q c)).map firstCoord =
      densityMeasure (profileMarginal n s w q c) := by
  classical
  let f (z : ℝ) := ENNReal.ofReal (exp (-(q*z))/c)
  have hf : Measurable f := by unfold f; fun_prop
  have hi {T : Type} [MeasureSpace T] (S : Set T) (mS : MeasurableSet S) (g : T→ℝ) :
      densityMeasure (S.indicator g) = (volume.restrict S).withDensity (fun x => ENNReal.ofReal (g x)) := by
    unfold densityMeasure
    rw [←withDensity_indicator mS]
    congr 1
    funext x;by_cases h : x∈S <;> simp [h,ENNReal.ofReal]
  rw [profileDensity,hi _ (body_meas hs hw)]
  change ((volume.restrict _).withDensity (f ∘ firstCoord)).map firstCoord = _
  rw [weighted_image _ first_meas hf,body_projection _ hs _ hw,←withDensity_mul _ (by fun_prop) hf,profileMarginal,hi _ hs]
  congr 1; funext x
  simp only [Pi.mul_apply,f,div_eq_mul_inv,ENNReal.ofReal_mul (exp_pos _).le,←mul_assoc]
  rw [ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (pow_nonneg (le_max_right _ _) _)),
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_pow (le_max_right _ _)]
  simp [ENNReal.ofReal_max,mul_comm]

theorem profile_source {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ→ℝ} (hw : Measurable w)
    (hconc : ConcaveOn ℝ s w) (q : ℝ) {c : ℝ} (hc : 0<c)
    (prob : IsProbabilityMeasure (densityMeasure (profileMarginal n s w q c)))
    (int : Integrable id (densityMeasure (profileMarginal n s w q c))) :
    ∃ src : InformationSource n,
      src.law.toMeasure = (densityMeasure (profileMarginal n s w q c)).map
        (fun z => q*(z-∫ v,v ∂densityMeasure (profileMarginal n s w q c))/sqrt (dim n)) := by
  classical
  let f := profileDensity n s w q c
  let μ := densityMeasure f
  let ν := densityMeasure (profileMarginal n s w q c)
  have law : μ.map firstCoord=ν := profile_law hs hw q hc
  haveI : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun m : Measure ℝ => m univ) law
    simpa [Measure.map_apply first_meas .univ,ν] using H⟩
  have hi : Integrable (firstCoord (n:=n)) μ := by
    change Integrable id ν at int
    rw [←law] at int
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable id (μ.map firstCoord)) first_meas.aemeasurable).mp int
  have body : {x | 0<f x}=profileBody n s w := by
    ext x;by_cases h : x∈profileBody n s w <;> simp [f,profileDensity,h,div_pos (exp_pos _) hc]
  have aff (x) (hx : x∈profileBody n s w) : information f x=q*firstCoord x+log c := by
    simp [information,f,profileDensity,hx,Real.log_div (exp_pos _).ne' hc.ne',Real.log_exp];ring
  have fm : Measurable f := by
    apply Measurable.indicator _ (body_meas hs hw)
    exact ((measurable_const.mul first_meas).neg.exp).div_const _
  have nn (x) : 0≤f x := indicator_nonneg (fun _ _ => (div_pos (exp_pos _) hc).le) _
  have af : information f =ᵐ[μ] fun x => q*firstCoord x+log c := by
    apply (ae_withDensity_iff (fm.real_toNNReal.coe_nnreal_ennreal)).2
    filter_upwards with x hx
    apply aff x
    rw [←body]; change 0<f x; by_contra! h; have eq := le_antisymm h (nn x); simp [eq] at hx
  have fint : Integrable (information f) μ := ((hi.const_mul q).add (integrable_const _)).congr af.symm
  have cv : ConvexOn ℝ {x | 0<f x} (information f) := by
    rw [body]
    refine ConvexOn.congr ?_ (fun x h => (aff x h).symm)
    refine ⟨body_convex hconc,?_⟩
    intro x hx y hy a b ha hb hab
    change q*(a*firstCoord x+b*firstCoord y)+log c ≤ a*(q*firstCoord x+log c)+b*(q*firstCoord y+log c)
    nlinarith only [congrArg (fun r : ℝ => r*log c) hab]
  let src : InformationSource n := ⟨f,fm,nn,inferInstance,cv,fint⟩
  refine ⟨src,?_⟩
  have mean : ∫x,information f x ∂μ = q*(∫z,z ∂ν)+log c := by
    rw [integral_congr_ae af,integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul,←law,integral_map first_meas.aemeasurable (by fun_prop)]
  let g (z : ℝ) := q*(z-∫ v,v ∂ν)/sqrt (dim n)
  have C : src.centered =ᵐ[μ] g ∘ firstCoord := by
    filter_upwards [af] with x h
    change (information f x-(∫y, information f y ∂μ))/sqrt (dim n)=_
    rw [h,mean]; dsimp [g];ring
  change μ.map src.centered = ν.map g
  rw [Measure.map_congr C,←Measure.map_map (by unfold g;fun_prop) first_meas,law]

end InformationFluctuations
