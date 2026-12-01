module
public import SolvedProblems.RieszBallAnnulus
public import SolvedProblems.RieszEnergyVariationCore
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set Filter Real MeasureTheory Topology
open scoped ENNReal
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

/-- The three-dimensional logarithmic radial energy. -/
def radialEnergy (ν:Measure ℝ) (α γ:ℝ) := RieszVariation.energy logKernel (fun x=>γ*x^α) ν

def shellMinimal (ν:Measure ℝ) (α γ:ℝ) :=
  RieszVariation.shellMinimal logKernel (fun x=>γ*x^α) ν (Ioi 0)

theorem logKernel_measurable : Measurable (fun p:ℝ×ℝ=>logKernel p.1 p.2) := by
  unfold logKernel radialNumerator logPrimitive
  fun_prop

theorem kernel_source_continuous {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (r:ℝ) :
    Continuous (fun t=>logKernel r (z t)) :=
  ((numerator_joint zc zp).comp (show Continuous (fun t:T=>(r,t)) by fun_prop)).div_const _

def kernelMean (μ:Measure T) (z:T→ℝ) (r:ℝ) := ∫ t,logKernel r (z t) ∂μ

theorem kernelMean_eq (μ:Measure T) (z:T→ℝ) (r:ℝ) :
    kernelMean μ z r=(∫ t,radialNumerator (z t) r ∂μ)/r := by
  simp only [kernelMean,logKernel,integral_div]

theorem kernelMean_measurable (μ:Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) : Measurable (kernelMean μ z) := by
  simp_rw [show kernelMean μ z=(fun r=>(∫ t,radialNumerator (z t) r ∂μ)/r) by funext r;exact kernelMean_eq ..]
  exact (compact_integral_continuous μ (fun r t=>radialNumerator (z t) r) (numerator_joint zc zp)).measurable.div measurable_id

theorem kernelMean_continuousOn (μ:Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) : ContinuousOn (kernelMean μ z) (Ioi 0) := by
  rw [show kernelMean μ z=(fun r=>(∫ t,radialNumerator (z t) r ∂μ)/r) by funext r;exact kernelMean_eq ..]
  exact (compact_integral_continuous μ (fun r t=>radialNumerator (z t) r) (numerator_joint zc zp)).continuousOn.div continuousOn_id (fun _ hr=>ne_of_gt hr)

def meanPair (μ:Measure T) (z:T→ℝ) := ∫ t,kernelMean μ z (z t) ∂μ

def meanCost (μ:Measure T) (z:T→ℝ) (α γ : ℝ) := ∫ t, γ*(z t)^α ∂μ

theorem rpow_source_continuous {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) :
    Continuous (fun t=>γ*(z t)^α) :=
  continuous_const.mul (zc.rpow_const (fun t=>Or.inl (zp t).ne'))


theorem logKernel_symm_all (x y:ℝ) : logKernel x y=logKernel y x := by
  simp only [logKernel,radialNumerator,logPrimitive,show y-x=-(x-y) by ring,log_neg_eq_log,
    neg_sq,add_comm y x,div_eq_mul_inv,mul_inv_rev]
  ring

theorem mean_map (μ:Measure T) {z:T→ℝ} (zc:Continuous z) (r:ℝ) :
    RieszVariation.mean logKernel (μ.map z) r=kernelMean μ z r :=
  integral_map zc.measurable.aemeasurable
    ((logKernel_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

theorem finiteEnergy_map (μ:Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) (α γ:ℝ) :
    RieszVariation.FiniteEnergy logKernel (fun x=>γ*x^α) (μ.map z) := by
  refine ⟨logKernel_measurable,logKernel_symm_all,?_,?_,?_⟩
  · intro x
    exact (integrable_map_measure (logKernel_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable zc.measurable.aemeasurable).2
      (compact_integrable μ (kernel_source_continuous zc zp x))
  · rw [show RieszVariation.mean logKernel (μ.map z)=kernelMean μ z from funext (mean_map μ zc)]
    apply (integrable_map_measure (kernelMean_measurable μ zc zp).aestronglyMeasurable zc.measurable.aemeasurable).2
    have hc := kernelMean_continuousOn μ zc zp
    exact compact_integrable μ (hc.comp_continuous (f:=z) (g:=kernelMean μ z) zc zp)
  · apply (integrable_map_measure (show Measurable (fun x:ℝ=>γ*x^α) by fun_prop).aestronglyMeasurable zc.measurable.aemeasurable).2
    exact compact_integrable μ (rpow_source_continuous zc zp α γ)

theorem field_map (μ:Measure T) {z:T→ℝ} (zc:Continuous z) (α γ r:ℝ) :
    RieszVariation.field logKernel (fun x=>γ*x^α) (μ.map z) r=logField μ z α γ r := by
  rw [RieszVariation.field,mean_map μ zc]
  rfl

theorem shell_contact (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) (mins:shellMinimal (μ.map z) α γ) (t:T) :
    IsMinOn (logField μ z α γ) (Ioi 0) (z t) := by
  let c := RieszVariation.level logKernel (fun x=>γ*x^α) (μ.map z)
  have H := finiteEnergy_map μ zc zp α γ
  have pos : ∀ᵐ x∂μ.map z,x∈Ioi (0:ℝ) :=
    (ae_map_iff zc.measurable.aemeasurable measurableSet_Ioi).2 (ae_of_all _ zp)
  have e := ae_of_ae_map zc.measurable.aemeasurable (RieszVariation.euler_contact H mins pos)
  have ae : (fun s=>logField μ z α γ (z s))=ᵐ[μ] (fun _=>c) := by
    filter_upwards [e] with s hs
    rw [field_map μ zc] at hs
    exact hs
  have hc : Continuous (fun t=>kernelMean μ z (z t)) :=
    (kernelMean_continuousOn μ zc zp).comp_continuous (f:=z) (g:=kernelMean μ z) zc zp
  have eq := Measure.eq_of_ae_eq ae ((rpow_source_continuous zc zp α γ).add hc) continuous_const
  apply isMinOn_iff.mpr
  intro r hr
  have h:=RieszVariation.euler_lower H mins hr
  rw [field_map μ zc] at h
  change logField μ z α γ (z t)≤_
  calc
    _ = c := congrFun eq t
    _ ≤ _ := h

end RieszAnnulus
