module

public import SolvedProblems.SpatialNormalizedLoss
public import SolvedProblems.SpatialTransverseVariance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]

def pairError (R : ℝ) (z : Space d × Space d) := if ‖z.1‖≤R/2 ∧ ‖z.2‖≤R/2 then 0 else pairBound z

theorem pairError_mem (R : ℝ) : Measurable (pairError (d:=d) R) := by
  apply Measurable.ite
  · exact (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
      (measurableSet_le continuous_snd.norm.measurable measurable_const)
  · exact measurable_const
  · unfold pairBound; fun_prop

theorem pairError_bound (R : ℝ) (z : Space d × Space d) : ‖pairError R z‖ ≤ pairBound z := by
  have pos : 0≤pairBound z := by unfold pairBound; positivity
  unfold pairError
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg pos,pos]

theorem pairError_integrable (hm : Integrable (fun x : Space d => ‖x‖^2) P) (R : ℝ) :
    Integrable (pairError R) (P.prod P) :=
  (pair_integrable P hm).mono' (pairError_mem R).aestronglyMeasurable (.of_forall (pairError_bound R))

theorem pairError_limit (hm : Integrable (fun x : Space d => ‖x‖^2) P) :
    Tendsto (fun R => ∫ z, pairError R z ∂P.prod P) atTop (𝓝 0) := by
  have h : Tendsto (fun R => ∫ z, pairError R z ∂P.prod P) atTop (𝓝 (∫ _, (0:ℝ) ∂P.prod P)) := by
    apply tendsto_integral_filter_of_dominated_convergence pairBound
    · exact .of_forall fun R => (pairError_mem R).aestronglyMeasurable
    · exact .of_forall fun R => .of_forall (pairError_bound R)
    · exact pair_integrable P hm
    · apply Eventually.of_forall
      intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (2*(‖z.1‖+‖z.2‖))] with R hR
      simp [pairError,show ‖z.1‖≤R/2 by linarith [norm_nonneg z.2],show ‖z.2‖≤R/2 by linarith [norm_nonneg z.1]]
  simpa using h

theorem error_meas (p R : ℝ) : Measurable (errorBound (d:=d) p R) := by
  apply Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
  · fun_prop
  · fun_prop

theorem error_integrable {p R : ℝ} (hp : 2≤p) (hr : 0<R) (hm : Integrable (fun x : Space d => ‖x‖^2) P) :
    Integrable (errorBound p R) P := by
  apply (hm.const_mul (2+tailConstant p)).mono' (error_meas p R).aestronglyMeasurable
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_of_nonneg (error_bounds hp hr x).1] using (error_bounds hp hr x).2

theorem error_limit {p : ℝ} (hp : 2<p) (hm : Integrable (fun x : Space d => ‖x‖^2) P) :
    Tendsto (fun R => ∫ x, errorBound p R x ∂P) atTop (𝓝 0) := by
  have h : Tendsto (fun R => ∫ x, errorBound p R x ∂P) atTop (𝓝 (∫ _, (0:ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (2+tailConstant p)*‖x‖^2)
    · exact .of_forall fun R => (error_meas p R).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
      filter_upwards with x
      simpa [Real.norm_eq_abs,abs_of_nonneg (error_bounds hp.le hr x).1] using (error_bounds hp.le hr x).2
    · exact hm.const_mul _
    · apply Eventually.of_forall
      intro x
      have lim : Tendsto (fun R : ℝ => 2*‖x‖^p / R^(p-2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hp))
      apply lim.congr'
      filter_upwards [eventually_ge_atTop (2*‖x‖)] with R hR
      simp [errorBound,show ‖x‖≤R/2 by linarith]
  simpa using h

end SpatialPowerQuantiles
