module
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set MeasureTheory Filter Topology

/-- The same Borel radius law, regarded as a probability on its topological support. -/
def supportLaw (ν : Measure ℝ) : Measure ν.support := ν.comap ((↑) : ν.support→ℝ)

theorem supportLaw_map (ν:Measure ℝ) :
    (supportLaw ν).map ((↑) : ν.support→ℝ)=ν := by
  rw [supportLaw,map_comap_subtype_coe (Measure.isClosed_support (μ:=ν)).measurableSet ν]
  exact Measure.restrict_eq_self_of_ae_mem (Measure.support_mem_ae (μ:=ν))

instance supportLaw_probability (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (supportLaw ν) :=
  (Measure.isProbabilityMeasure_map_iff (μ:=supportLaw ν) measurable_subtype_coe.aemeasurable).mp
    (by rw [supportLaw_map];infer_instance)

instance supportLaw_openPos (ν:Measure ℝ) : (supportLaw ν).IsOpenPosMeasure := by
  constructor
  intro U hu hne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨p,hp⟩ := hne
  have hv := (Measure.mem_support_iff_forall (μ:=ν) p.val).mp p.property V (hV.mem_nhds hp)
  have hv' := hv.ne'
  rw [←supportLaw_map ν,Measure.map_apply measurable_subtype_coe hV.measurableSet] at hv'
  exact hv'

end RieszAnnulus
