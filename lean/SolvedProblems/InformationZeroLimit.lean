module

public import SolvedProblems.InformationLimitLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology

def unitBody (n : ℕ) : Set (Space n) :=
  (WithLp.ofLp : Space n → Fin (n+1) → ℝ) ⁻¹' Icc (fun _ => 0) (fun _ => 1)
theorem unitBody_measurable (n : ℕ) : MeasurableSet (unitBody n) :=
  (PiLp.continuous_ofLp ..).measurable measurableSet_Icc
theorem unitBody_mass (n : ℕ) : volume (unitBody n)=1 := by
  rw [unitBody,(PiLp.volume_preserving_ofLp (Fin (n+1))).measure_preimage
    measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi]
  simp
theorem unitBody_convex (n : ℕ) : Convex ℝ (unitBody n) :=
  (convex_Icc _ _).linear_preimage ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toLinearEquiv.toLinearMap)

def unitLawSource (n : ℕ) : InformationSource n := by
  classical
  let f := (unitBody n).indicator (fun _ => (1:ℝ))
  have info : information f = fun _ => 0 := by
    funext x; by_cases h : x∈unitBody n <;> simp [information,f,h]
  have body : {x | 0<f x} = unitBody n := by
    ext x; by_cases h : x∈unitBody n <;> simp [f,h]
  have eq : densityMeasure f = volume.restrict (unitBody n) := by
    unfold densityMeasure
    rw [←withDensity_indicator_one (μ:=volume) (unitBody_measurable n)]
    congr 1;funext x;by_cases h : x∈unitBody n <;> simp [f,h]
  refine ⟨f,measurable_const.indicator (unitBody_measurable n),fun _ => indicator_nonneg (fun _ _=>zero_le_one) _,?_,?_,?_⟩
  · exact ⟨by rw [eq,Measure.restrict_apply_univ,unitBody_mass]⟩
  · rw [info,body]; exact convexOn_const 0 (unitBody_convex n)
  · rw [info]; exact integrable_zero _ _ _

theorem unitLaw_centered (n : ℕ) : (unitLawSource n).centered = fun _ => 0 := by
  classical
  have h : information (unitLawSource n).density = fun _ => 0 := by
    funext x; by_cases hx : x∈unitBody n <;> simp [unitLawSource,information,hx]
  funext x; simp [InformationSource.centered,h]

theorem zero_information_limit : WeakInfoLimit (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ) := by
  refine ⟨id,unitLawSource,tendsto_id,?_⟩
  have same (n : ℕ) : (unitLawSource n).law = (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply Subtype.ext
    letI := (unitLawSource n).probability
    change (densityMeasure (unitLawSource n).density).map _ = Measure.dirac 0
    rw [unitLaw_centered,Measure.map_const]
    simp
  change Tendsto (fun n => (unitLawSource n).law) atTop _
  simp_rw [same]
  exact tendsto_const_nhds
end InformationFluctuations
