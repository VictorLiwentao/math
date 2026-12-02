module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Filter Set MeasureTheory Topology
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T]
  [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
theorem compact_integrable (μ : Measure T) [IsFiniteMeasure μ] {f : T→ℝ} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem compact_integral_continuous (μ : Measure T) [IsFiniteMeasure μ]
    (f : ℝ→T→ℝ) (h : Continuous f.uncurry) : Continuous (fun x=>∫ t,f x t ∂μ) := by
  simpa using continuous_parametric_integral_of_continuous (μ:=μ) h isCompact_univ

theorem compact_integral_deriv (μ : Measure T) [IsFiniteMeasure μ]
    (f g : ℝ→T→ℝ) {K : Set ℝ} {x : ℝ} (Kc : IsCompact K) (Kn : K∈𝓝 x)
    (fc : ContinuousOn f.uncurry (K ×ˢ univ)) (gc : ContinuousOn g.uncurry (K ×ˢ univ))
    (diff : ∀ t r,r∈K→HasDerivAt (fun u=>f u t) (g r t) r) :
    HasDerivAt (fun u=>∫ t,f u t ∂μ) (∫ t,g x t ∂μ) x := by
  have hc {φ : ℝ→T→ℝ} (h : ContinuousOn φ.uncurry (K ×ˢ univ)) {r} (hr:r∈K) : Continuous (φ r) :=
    h.comp_continuous (show Continuous (fun t : T=>(r,t)) by fun_prop) (fun t=>⟨hr,mem_univ t⟩)
  obtain ⟨C,hC⟩ := (Kc.prod (isCompact_univ (X:=T))).exists_bound_of_continuousOn gc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) Kn
    (by filter_upwards [Kn] with r hr;exact (hc fc hr).aestronglyMeasurable) (compact_integrable μ (hc fc (mem_of_mem_nhds Kn)))
    (hc gc (mem_of_mem_nhds Kn)).aestronglyMeasurable
    (ae_of_all _ (fun t r hr=>hC (r,t) ⟨hr,mem_univ t⟩)) (integrable_const C)
    (ae_of_all _ diff)).2
end RieszAnnulus
