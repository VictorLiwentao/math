module
public import SolvedProblems.FifthHarmonicGaussian
@[expose] public section
noncomputable section
namespace FifthDisk
open Real Set MeasureTheory
open scoped ENNReal
theorem perturbation_upper (x : ℂ) : depth law x ≤ ((1006/1000:ℝ)^2)*depth baseLaw x := by
  let k : ℝ := 1006/1000
  have hk : 0≤k := by norm_num [k]
  have point (w : ℂ) : ENNReal.ofReal (density w)≤ENNReal.ofReal k*eGaussian w := by
    rw [eGaussian,←ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    unfold density;rw [mul_comm k]
    exact mul_le_mul_of_nonneg_left (by dsimp [k,eps];linarith [(abs_le.mp (abs_h w)).2]) (gaussian_pos _).le
  have h : (law.prod law) (diskSet x) ≤ ENNReal.ofReal (k^2)*((baseLaw.prod baseLaw) (diskSet x)) := by
    unfold law baseLaw
    rw [prod_withDensity density_meas.ennreal_ofReal density_meas.ennreal_ofReal,prod_withDensity gaussian_meas.ennreal_ofReal gaussian_meas.ennreal_ofReal,
      withDensity_apply _ (disk_meas x),withDensity_apply _ (disk_meas x),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    apply (mul_le_mul' (point p.1) (point p.2)).trans_eq
    rw [ENNReal.ofReal_pow hk];unfold eGaussian;ring
  have bd : ENNReal.ofReal (k^2)*((baseLaw.prod baseLaw) (diskSet x))≠⊤ := by rw [gaussian_event];finiteness
  have th := ENNReal.toReal_mono bd h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg k),depth,Measure.real] using th
/-- Every point at least 1/2 away from zero has strictly smaller depth than the origin. -/
theorem exterior_below {x : ℂ} (hx : 1/2≤‖x‖) : depth law x < depth law 0 := by
  rw [origin_exact]
  apply (perturbation_upper x).trans_lt
  rw [gaussian_depth,Complex.normSq_eq_norm_sq]
  have expbd : exp (-‖x‖^2/2) ≤ 8/9 := by
    rw [neg_div,show -(‖x‖^2/2) = -(‖x‖^2/2) by rfl,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    have := add_one_le_exp (‖x‖^2/2)
    nlinarith [sq_nonneg (‖x‖-1/2)]
  linarith
end FifthDisk
