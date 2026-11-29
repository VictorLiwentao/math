module

public import SolvedProblems.SphericalEntropySurface
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Metric Set

namespace SphericalEntropy

theorem cap_mass {s} (x : Sphere s) {r : ℝ} (hr : 0<r) (hr' : r≤2) :
    (r/4)^(s+1) ≤ (surface s).real (ball x r) := by
  let d := s+1
  let V : Measure (Ambient s) := volume
  have hd : Module.finrank ℝ (Ambient s)=d := finrank_euclideanSpace_fin
  have hv : 0<V.real (ball 0 1) := ENNReal.toReal_pos (Metric.measure_ball_pos V _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hm := V.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball hr x
  rw [hd] at hm
  have hf : (Measure.toSphereBallBound d r:ℝ)= (d:ℝ)*(r/4)^d := by
    unfold Measure.toSphereBallBound
    rw [ite_eq_left ⟨Nat.succ_ne_zero _,hr⟩]
    simp [min_eq_left (show Real.toNNReal r≤2 by exact_mod_cast (Real.toNNReal_le_iff_le_coe.mpr hr')),
      Real.coe_toNNReal _ hr.le]
  rw [hf] at hm
  change _ ≤ ((V.toSphere univ)⁻¹ • V.toSphere).real _
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_inv]
  change _ ≤ (V.toSphere.real univ)⁻¹ * _
  rw [V.toSphere_real_apply_univ,hd,inv_mul_eq_div,le_div_iff₀ (mul_pos (by dsimp [d]; positivity) hv)]
  linarith

/-- A Lipschitz lower bound on a spherical cap yields an L² lower bound
against normalized surface measure. -/
theorem integral_square_cap {s} (f : C(Sphere s,ℝ)) (x : Sphere s) {r a : ℝ}
    (hr : 0<r) (hr' : r≤2) (ha : 0≤a) (hf : ∀ y ∈ ball x r, a≤|f y|) :
    (r/4)^(s+1)*a^2 ≤ ∫ y, (f y)^2 ∂surface s := by
  apply (mul_le_mul_of_nonneg_right (cap_mass x hr hr') (sq_nonneg _)).trans
  rw [←smul_eq_mul,←integral_indicator_const _ measurableSet_ball]
  apply integral_mono ((integrable_const _).indicator measurableSet_ball)
    ((f.continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro y
  by_cases hy : y∈ball x r
  · rw [indicator_of_mem hy]
    exact (pow_le_pow_left₀ ha (hf y hy) _).trans_eq (sq_abs _)
  · simpa [hy] using sq_nonneg (f y)

end SphericalEntropy
