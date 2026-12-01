module

public import SolvedProblems.InformationExponentialSmoothing
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Filter Real Set
open scoped Topology

/-- Add an independent copy of the fixed noise, rescaled by t. -/
def perturbLaw (ν η : ProbabilityMeasure ℝ) (t : ℝ) : ProbabilityMeasure ℝ :=
  ((ν.prod (η.map (t*·))).map (fun z => z.1+z.2))

theorem perturbLaw_converges {ν : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (η : ProbabilityMeasure ℝ) {t : ℕ→ℝ}
    (vanish : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n=>perturbLaw (ν n) η (t n)) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro x
  have hx := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp weak x
  have ht : Tendsto (fun n=>t n*x) atTop (𝓝 0) := by simpa using vanish.mul_const x
  have hnoise : Tendsto (fun n=>charFun (η : Measure ℝ) (t n*x)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_charFun (μ:=(η : Measure ℝ))).continuousAt.tendsto.comp ht
  have eq (n : ℕ) : charFun (perturbLaw (ν n) η (t n) : Measure ℝ) x =
      charFun (ν n : Measure ℝ) x * charFun (η : Measure ℝ) (t n*x) := by
    change charFun (((ν n : Measure ℝ).prod ((η.map (t n*·)) : Measure ℝ)).map (fun z=>z.1+z.2)) x = _
    rw [ProbabilityTheory.charFun_map_add_prod_eq_mul,Pi.mul_apply,ProbabilityMeasure.toMeasure_map,charFun_map_mul]
  simpa only [eq,mul_one] using hx.mul hnoise

end InformationFluctuations
