import DMM.AnalyticRank
import DMM.BaseFree
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! An unconditional lower test via the degree-two transition function
of the fixed conic. This uses the checked base-point certificate at zero. -/
noncomputable section
namespace DMM
open Function Set Filter Topology InnerProductSpace Metric

theorem conic_transition {z : ℂ} (hz : z ≠ 0) :
    conicValue .X z = 2 * Real.log ‖z‖ + conicValue .W z⁻¹ := by
  have h : param .X z = scaled (z^2) (param .W z⁻¹) := by
    simp only [param,scaled,Point.mk.injEq,mul_one,mul_zero]
    refine ⟨?_,?_,trivial,trivial⟩ <;> field_simp
  unfold conicValue
  rw [h,scaled_toLift,green_scale (basefree_zero ℂ) (param_ne _ _) (pow_ne_zero _ hz),
    norm_pow,Real.log_pow]
  norm_num

theorem conic_large_circle :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ sphere (0:ℂ) |R|,
      conicValue .X 0 + 1 ≤ conicValue .X z := by
  have hc := conic_continuous (basefree_zero ℂ) .W
  obtain ⟨m,hb⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  let a := conicValue .X 0
  let R := Real.exp (|m|+|a|+1)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hr : 0 < R := zero_lt_one.trans hR
  refine ⟨R,hr,?_⟩
  intro z hz
  rw [mem_sphere,dist_zero_right,abs_of_pos hr] at hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ hr.ne')
  have he : z⁻¹ ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_inv,hz]
    exact inv_le_one_of_one_le₀ hR.le
  have b := hb z⁻¹ he
  rw [Real.norm_eq_abs] at b
  rw [conic_transition hn,hz]
  change a + 1 ≤ 2 * Real.log (Real.exp (|m|+|a|+1)) + _
  rw [Real.log_exp]
  linarith [le_abs_self a,le_abs_self m,abs_nonneg a,abs_nonneg m,
    neg_le_abs (conicValue .W z⁻¹)]

theorem conic_green_nonharmonic : ∃ z : ℂ, ¬ HarmonicAt (conicValue .X) z := by
  by_contra! harm
  obtain ⟨R,_,hR⟩ := conic_large_circle
  have hh : HarmonicOnNhd (conicValue .X) (closedBall (0:ℂ) |R|) := fun z _ => harm z
  have h := Real.circleAverage_mono (circleIntegrable_const _ 0 R)
    (conic_continuous (basefree_zero ℂ) .X).continuousOn.circleIntegrable' hR
  rw [Real.circleAverage_const,hh.circleAverage_eq] at h
  linarith
end DMM
