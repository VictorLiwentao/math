module

public import SolvedProblems.SpatialLossEstimates
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ}

theorem shifted_power {M a q : ℝ} (hm : 0≤M) (ha : 0≤a) (hq : 0≤q) :
    (a+M)^q ≤ (1+M)^q*(1+a^q) := by
  have base : 0≤(1+M)^q := Real.rpow_nonneg (by linarith) _
  have pos := Real.rpow_nonneg ha q
  by_cases h : a≤1
  · have H := Real.rpow_le_rpow (add_nonneg ha hm) (show a+M≤1+M by linarith) hq
    nlinarith [mul_nonneg base pos]
  · have H := Real.rpow_le_rpow (add_nonneg ha hm) (show a+M≤(1+M)*a by nlinarith [mul_nonneg hm (show 0≤a-1 by linarith)]) hq
    rw [Real.mul_rpow (by linarith) ha] at H
    linarith

def envelope (p M : ℝ) (x : Space d) := (2*p*(1+M)^(p-1)*M)*(1+‖x‖^(p-1))

theorem bounded_increment {p M : ℝ} (hp : 2≤p) {w c : Space d} (hw : ‖w‖≤1) (hc : ‖c‖≤M) (x : Space d) :
    |loss p w (x-c)-loss p w x| ≤ envelope p M x := by
  have hm := (norm_nonneg c).trans hc
  have H := loss_difference hp hw (x:=x-c) (y:=x) (L:=‖x‖+M)
    (by linarith [norm_sub_le x c]) (by linarith)
  rw [sub_sub_cancel_left,norm_neg] at H
  have sh := shifted_power hm (norm_nonneg x) (show 0≤p-1 by linarith)
  have ll := mul_le_mul sh hc (norm_nonneg c) (show 0≤(1+M)^(p-1)*(1+‖x‖^(p-1)) by positivity)
  unfold envelope
  nlinarith [mul_le_mul_of_nonneg_left ll (show 0≤2*p by linarith)]

variable (P : Measure (Space d)) [IsProbabilityMeasure P]

theorem envelope_integrable {p : ℝ} (M : ℝ) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P) :
    Integrable (envelope p M) P := ((integrable_const (1:ℝ)).add hm).const_mul _

theorem natural_integrable {p : ℝ} (hp : 2≤p) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P)
    {w : Space d} (hw : ‖w‖≤1) (c : Space d) : Integrable (fun x => loss p w (x-c)-loss p w x) P := by
  have sm : Continuous (fun x : Space d => loss p w (x-c)-loss p w x) :=
    ((loss_continuous hp w).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp w)
  apply (envelope_integrable P ‖c‖ hm).mono' sm.aestronglyMeasurable
  exact .of_forall fun x => bounded_increment hp hw le_rfl x

theorem uniform_compact_lower {p : ℝ} (hp : 2≤p) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P)
    (M : ℝ) {w c : Space d} (hw : ‖w‖≤1) (hc : ‖c‖≤M) :
    -(∫ x, envelope p M x ∂P) ≤ objective P p w c := by
  rw [←integral_neg]
  exact integral_mono (envelope_integrable P M hm).neg (natural_integrable P hp hm hw c)
    (fun x => (abs_le.mp (bounded_increment hp hw hc x)).1)

theorem joint_cont {p : ℝ} (hp : 2≤p) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P) (M : ℝ) :
    ContinuousOn (fun wc : Space d × Space d => objective P p wc.1 wc.2)
      ((Metric.closedBall 0 1) ×ˢ (Metric.closedBall 0 M)) := by
  apply continuousOn_of_dominated (bound:=envelope p M)
  · intro wc _
    exact (((loss_continuous hp wc.1).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp wc.1)).aestronglyMeasurable
  · intro wc h
    exact .of_forall fun x => bounded_increment hp (by simpa [Metric.mem_closedBall] using h.1)
      (by simpa [Metric.mem_closedBall] using h.2) x
  · exact envelope_integrable P M hm
  · apply Eventually.of_forall
    intro x
    unfold loss
    apply Continuous.continuousOn
    fun_prop (disch := first | positivity | linarith)

theorem leading_lower {p : ℝ} (hp : 1≤p) (w c : Space d) :
    (1-‖w‖)*‖c‖^p≤loss p w (-c) := by
  rw [loss_factor hp,norm_neg,inner_neg_right]
  have pow := rpow_step (norm_nonneg c) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at pow
  rw [pow]
  nlinarith [mul_le_mul_of_nonneg_right (real_inner_le_norm w c) (Real.rpow_nonneg (norm_nonneg c) (p-1))]

end SpatialPowerQuantiles
