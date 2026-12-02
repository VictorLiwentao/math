module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ReuleauxEquilibrium
open Real Complex MeasureTheory Set Metric
open scoped NNReal ENNReal

def anglePoint (a : ℝ) : ℂ := Complex.exp (I * (a : ℂ))

private theorem chord (a b : ℝ) :
    dist (anglePoint a) (anglePoint b) = |2*Real.sin ((a-b)/2)| := by
  have factor : anglePoint a - anglePoint b = anglePoint b * (anglePoint (a-b) - 1) := by
    simp only [anglePoint, mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [dist_eq_norm, factor, norm_mul, anglePoint, Complex.norm_exp_I_mul_ofReal, one_mul,
      anglePoint, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

def upperCorner := anglePoint (π/6)
def lowerCorner := anglePoint (-(π/6))

/-- The unit Reuleaux triangle. Its three centers are 0 and the two unit
complex numbers at arguments +π/6 and -π/6. -/
def body : Set ℂ := Metric.closedBall 0 1 ∩ Metric.closedBall upperCorner 1 ∩ Metric.closedBall lowerCorner 1

def chordLength := 2 * Real.sin (π/12)
def transition := Real.log 2 / Real.log (2 * Real.cos (π/12))

private theorem trig_facts : 0 < chordLength ∧ chordLength < 1 ∧
    chordLength * (2*Real.cos (π/12)) = 1 := by
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0<π/12 by linarith) (show π/12<π by linarith)
  have step := Real.strictMonoOn_sin (show π/12∈Icc (-(π/2)) (π/2) by constructor <;> linarith)
    (show π/6∈Icc (-(π/2)) (π/2) by constructor <;> linarith) (show π/12<π/6 by linarith)
  rw [Real.sin_pi_div_six] at step
  have dbl := Real.sin_two_mul (π / 12)
  rw [show 2*(π/12)=π/6 by ring, Real.sin_pi_div_six] at dbl
  dsimp [chordLength]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem norm_upper : ‖upperCorner‖ = 1 := Complex.norm_exp_I_mul_ofReal _
private theorem norm_lower : ‖lowerCorner‖ = 1 := Complex.norm_exp_I_mul_ofReal _
private theorem dist_upper_lower : dist upperCorner lowerCorner = 1 := by
  rw [upperCorner, lowerCorner, chord, show (π/6- -(π/6))/2=π/6 by ring, Real.sin_pi_div_six]
  norm_num
private theorem dist_upper_one : dist upperCorner 1 = chordLength := by
  have e : anglePoint 0 = 1 := by simp [anglePoint]
  rw [← e, upperCorner, chord, sub_zero, show (π/6)/2=π/12 by ring]
  exact abs_of_pos trig_facts.1
private theorem dist_lower_one : dist lowerCorner 1 = chordLength := by
  have e : anglePoint 0 = 1 := by simp [anglePoint]
  rw [← e, lowerCorner, chord, sub_zero, show (-(π/6))/2= -(π/12) by ring, Real.sin_neg,
    mul_neg, abs_neg]
  exact abs_of_pos trig_facts.1

private theorem above_half {t : ℝ} (ht : t < transition) : 1/2 < chordLength ^ t := by
  let a := 2 * Real.cos (π/12)
  have he : chordLength*a=1 := trig_facts.2.2
  have ha : 1 < a := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h trig_facts.1.le, trig_facts.2.1]
  have h : t * Real.log a < Real.log 2 := (lt_div_iff₀ (Real.log_pos ha)).mp ht
  have hc : chordLength = a⁻¹ := by rw [← one_div]; exact (eq_div_iff (by linarith : a ≠ 0)).mpr he
  rw [hc, Real.inv_rpow (by linarith : 0 ≤ a), inv_eq_one_div]
  apply one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by linarith) t)
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by norm_num : (0:ℝ)<2)]
  exact Real.exp_lt_exp.mpr (by linarith)


def sites : Fin 4 → ℂ := ![0, upperCorner, lowerCorner, 1]
def masses (e : ℝ) : Fin 4 → ℝ := ![(1-e)/3, (1-e)/3, (1-e)/3, e]

/-- Mix the uniform three-corner probability with mass e at the midpoint of
the arc opposite the origin. -/
def cornerMixture (e : ℝ) : Measure ℂ :=
  ∑ i, ENNReal.ofReal (masses e i) • Measure.dirac (sites i)

def energy (t : ℝ) (μ : Measure ℂ) := ∫ x, ∫ y, dist x y ^ t ∂μ ∂μ

private theorem masses_nn {e : ℝ} (h : e ∈ Icc 0 1) (i : Fin 4) : 0 ≤ masses e i := by
  fin_cases i <;> simp [masses] <;> linarith [h.1, h.2]

private theorem integration {e : ℝ} (h : e ∈ Icc 0 1) (f : ℂ → ℝ) :
    ∫ x, f x ∂cornerMixture e = ∑ i, masses e i * f (sites i) := by
  unfold cornerMixture
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal (masses_nn h _)]

private theorem valid_law {e : ℝ} (he : e ∈ Icc 0 1) :
    IsProbabilityMeasure (cornerMixture e) ∧ (cornerMixture e) bodyᶜ = 0 := by
  have site_mem (i : Fin 4) : sites i ∈ body := by
    have hc := trig_facts.2.1.le
    fin_cases i <;> simp [sites, body, Metric.mem_closedBall, dist_comm (0:ℂ) upperCorner, dist_comm (0:ℂ) lowerCorner,
      dist_comm (1:ℂ) upperCorner, dist_comm (1:ℂ) lowerCorner, dist_comm lowerCorner upperCorner, norm_upper, norm_lower,
      dist_upper_lower, dist_upper_one, dist_lower_one, hc]
  have hbody : MeasurableSet body := (isClosed_closedBall.inter isClosed_closedBall |>.inter isClosed_closedBall).measurableSet
  constructor
  · constructor
    calc
      _ = ∑ i, ENNReal.ofReal (masses e i) := by simp [cornerMixture, Measure.finsetSum_apply]
      _ = ENNReal.ofReal (∑ i, masses e i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => masses_nn he i)]
      _ = 1 := by simp [masses, Fin.sum_univ_four]; ring_nf
  · rw [cornerMixture, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [Measure.smul_apply, Measure.dirac_apply' _ hbody.compl, site_mem]

theorem energy_formula {e t : ℝ} (he : e ∈ Icc 0 1) (ht : 0<t) :
    energy t (cornerMixture e) = (1-e)^2 * (2/3) +
      2*e*(1-e)*((1+2*chordLength^t)/3) := by
  unfold energy
  rw [integration he]
  simp_rw [integration he]
  simp [Fin.sum_univ_four, masses, sites, Real.zero_rpow ht.ne',
    dist_comm (0:ℂ) upperCorner, dist_comm (0:ℂ) lowerCorner, dist_comm (1:ℂ) upperCorner, dist_comm (1:ℂ) lowerCorner, dist_comm lowerCorner upperCorner,
    norm_upper, norm_lower, dist_upper_lower, dist_upper_one, dist_lower_one]
  ring

/-- Below the claimed threshold an explicit probability on the Reuleaux
triangle has strictly greater distance-power energy than its corner law. -/
theorem subcritical_competitor {t : ℝ} (ht : 0<t) (hlt : t<transition) :
    IsProbabilityMeasure (cornerMixture 0) ∧ (cornerMixture 0) bodyᶜ = 0 ∧
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ bodyᶜ = 0 ∧
      energy t (cornerMixture 0) < energy t μ := by
  let U := (1+2*chordLength^t)/3
  have hu : 2/3<U := by dsimp [U]; linarith [above_half hlt]
  let e := (U-2/3)/(2*U-2/3)
  have hd : 0<2*U-2/3 := by linarith
  have ep : 0<e := div_pos (by linarith) hd
  have es : e<1 := (div_lt_one hd).mpr (by linarith)
  have he : e∈Icc 0 1 := ⟨ep.le, es.le⟩
  have hz : (0:ℝ)∈Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨pz, sz⟩ := valid_law hz
  obtain ⟨pe, se⟩ := valid_law he
  refine ⟨pz, sz, cornerMixture e, pe, se, ?_⟩
  rw [energy_formula hz ht, energy_formula he ht]
  change _ < (1-e)^2*(2/3)+2*e*(1-e)*U
  have eq : e * (2*U-2/3)=U-2/3 := (div_mul_cancel₀ _ hd.ne')
  have pos := mul_pos ep (sub_pos.mpr hu)
  nlinarith [congrArg (e * ·) eq]

end ReuleauxEquilibrium
