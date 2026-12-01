module
public import SolvedProblems.RieszAnnulusVariations
public import SolvedProblems.RieszAnnulusSupportLaw
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set Real Filter Topology MeasureTheory

theorem numerator_zero (r:ℝ) : radialNumerator r 0=0 := by
  simp [radialNumerator,logPrimitive,log_neg_eq_log]

theorem kernel_removable (r:ℝ) :
    Continuous (Function.update (logKernel r) 0 (radialNumeratorSlope r 0)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz:z=0
  · subst z
    have h := (radialNumerator_deriv r 0).continuousAt_div
    have ek : (fun x=>radialNumerator r x/x)=logKernel r := funext (fun x=>(logKernel_symm_all r x).symm)
    simpa only [numerator_zero,sub_zero,ek] using h
  · apply (continuousAt_update_of_ne hz).2
    have eq : logKernel r=(fun x=>radialNumerator r x/x) := funext (fun x=>logKernel_symm_all r x)
    rw [eq]
    exact (radialNumerator_deriv r z).continuousAt.div continuousAt_id hz

theorem integrable_logKernel_compact (ν:Measure ℝ) [IsFiniteMeasure ν]
    (kc:IsCompact ν.support) (r:ℝ) : Integrable (logKernel r) ν := by
  classical
  let f:=Function.update (logKernel r) 0 (radialNumeratorSlope r 0)
  have fi : Integrable f ν := by
    have h := (kernel_removable r).continuousOn.integrableOn_compact (μ:=ν) kc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (μ:=ν) (s:=ν.support) (Measure.support_mem_ae (μ:=ν))] at h
  have point : Integrable (({0}:Set ℝ).indicator (fun _=>logKernel r 0-f 0)) ν := by
    exact (integrable_const _).indicator (measurableSet_singleton 0)
  have eq : logKernel r=(fun x=>f x+({0}:Set ℝ).indicator (fun _=>logKernel r 0-f 0) x) := by
    funext x
    by_cases hx:x=0
    · subst x;simp
    · simp [f,hx,Function.update_of_ne hx]
  rw [eq]
  exact fi.add point

/-- Finite absolute pair energy is the sole interaction-integrability assumption for
a compact probability radius law. Every fixed-radius test shell has finite interaction. -/
theorem finiteEnergy_of_compact (ν:Measure ℝ) [IsProbabilityMeasure ν] (kc:IsCompact ν.support)
    {α:ℝ} (hp:0<α) (γ:ℝ)
    (pair:Integrable (fun p:ℝ×ℝ=>logKernel p.1 p.2) (ν.prod ν)) :
    RieszVariation.FiniteEnergy logKernel (fun x=>γ*x^α) ν := by
  refine ⟨logKernel_measurable,logKernel_symm_all,integrable_logKernel_compact ν kc,
    pair.integral_prod_left,?_⟩
  have hc : Continuous (fun x:ℝ=>γ*x^α) := continuous_const.mul (continuous_id.rpow_const fun _=>Or.inr hp.le)
  have h := hc.continuousOn.integrableOn_compact (μ:=ν) kc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (μ:=ν) (s:=ν.support) (Measure.support_mem_ae (μ:=ν))] at h
end RieszAnnulus
