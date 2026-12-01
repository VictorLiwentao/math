module
public import SolvedProblems.FifthHarmonicPlaneLaw
public import SolvedProblems.FifthHarmonicCurvature
@[expose] public section
noncomputable section
namespace FifthDisk
open MeasureTheory Real

/-- For the manuscript's explicit perturbation, two independent endpoints cover the origin
with the displayed exact probability. The density is positive, real analytic and strongly
log-concave with directional curvature at most −1/2. -/
theorem explicit_origin :
    IsProbabilityMeasure law ∧ (∀ z, 0 < density z ∧ AnalyticAt ℝ density z) ∧
    (∀ z v t, deriv (deriv (fun u => log (density (line z v u)))) t ≤ -(1/2)*‖v‖^2) ∧
    depth law 0 = (97199999:ℝ)/194400000 ∧ depth law 0 < 1/2 := by
  refine ⟨inferInstance, fun z => ⟨density_pos z, density_analytic z⟩, strong_log_concavity,
    origin_exact, ?_⟩
  rw [origin_exact];norm_num
end FifthDisk
