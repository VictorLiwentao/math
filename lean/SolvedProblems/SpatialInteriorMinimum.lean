module

public import SolvedProblems.SpatialNaturalMoment

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open Set MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}
def remainderConstant (p : ℝ) := 2*p*(2:ℝ)^(p-1)+2

theorem leading_error {p : ℝ} (hp : 2≤p) {w : Space d} (hw : ‖w‖≤1) (c x : Space d) :
    loss p w (-c)-(loss p w (x-c)-loss p w x) ≤
      remainderConstant p*(‖c‖^(p-1)*‖x‖ + ‖c‖*‖x‖^(p-1)) := by
  have E : 0≤remainderConstant p := by unfold remainderConstant; positivity
  have Rq := Real.rpow_nonneg (norm_nonneg c) (p-1)
  have Xq := Real.rpow_nonneg (norm_nonneg x) (p-1)
  have base (a : ℝ) (ha : 0≤a) : a^p=a^(p-1)*a := by
    have H := rpow_step ha (show 0≤p-1 by linarith); rwa [sub_add_cancel] at H
  by_cases h : ‖x‖≤‖c‖
  · have D := loss_difference hp hw (x:=x-c) (y:=-c) (L:=2*‖c‖)
      (by linarith [norm_sub_le x c]) (by rw [norm_neg]; linarith [norm_nonneg c])
    rw [show x-c-(-c)=x by abel,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg c)] at D
    have P := (loss_bounds (by linarith : 1≤p) hw x).2
    rw [base _ (norm_nonneg x)] at P
    have M := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg x) h (by linarith : 0≤p-1)) (norm_nonneg x)
    have N := mul_nonneg E (mul_nonneg (norm_nonneg c) Xq)
    unfold remainderConstant at N ⊢
    nlinarith only [(abs_le.mp D).1,P,M,N]
  · have h' := le_of_not_ge h
    have D := loss_difference hp hw (x:=x-c) (y:=x) (L:=2*‖x‖)
      (by linarith [norm_sub_le x c]) (by linarith [norm_nonneg x])
    rw [sub_sub_cancel_left,norm_neg,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg x)] at D
    have P := (loss_bounds (by linarith : 1≤p) hw (-c)).2
    rw [norm_neg,base _ (norm_nonneg c)] at P
    have M := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg c) h' (by linarith : 0≤p-1)) (norm_nonneg c)
    have N := mul_nonneg E (mul_nonneg Rq (norm_nonneg x))
    unfold remainderConstant at N ⊢
    nlinarith only [(abs_le.mp D).1,P,M,N]

variable (P : Measure (Space d)) [IsProbabilityMeasure P]

theorem exists_minimum {p : ℝ} (hp : 2≤p) (m1 : Integrable (fun x : Space d => ‖x‖) P)
    (mq : Integrable (fun x : Space d => ‖x‖^(p-1)) P) {w : Space d} (hw : ‖w‖<1) :
    ∃ x, ∀ y, objective P p w x ≤ objective P p w y := by
  let C := remainderConstant p
  let u := ∫ x, ‖x‖ ∂P
  let v := ∫ x, ‖x‖^(p-1) ∂P
  let R := max 1 (C*(u+v)/(1-‖w‖))
  have one : 1≤R := le_max_left ..
  have cv : 0≤C*v := mul_nonneg (by dsimp [C,remainderConstant]; positivity)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have outside (c : Space d) (hR : R≤‖c‖) : 0≤objective P p w c := by
    have hc := one.trans hR
    have M := (div_le_iff₀ (sub_pos.mpr hw)).mp ((le_max_right _ _).trans hR)
    have big : ‖c‖≤‖c‖^(p-1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hc (by linarith : (1:ℝ)≤p-1)
    have D := integral_mono ((integrable_const (loss p w (-c))).sub (natural_integrable P hp mq hw.le c))
      (((m1.const_mul (‖c‖^(p-1))).add (mq.const_mul ‖c‖)).const_mul C) (leading_error hp hw.le c)
    simp only [Pi.sub_apply,Pi.add_apply] at D
    rw [integral_sub (integrable_const _) (natural_integrable P hp mq hw.le c),integral_const,probReal_univ,one_smul,
      integral_const_mul,integral_add (m1.const_mul _) (mq.const_mul _),integral_const_mul,integral_const_mul] at D
    change loss p w (-c)-objective P p w c≤C*(‖c‖^(p-1)*u+‖c‖*v) at D
    have LL := leading_lower (by linarith : 1≤p) w c
    have pw := rpow_step (norm_nonneg c) (by linarith : 0≤p-1)
    rw [sub_add_cancel] at pw
    rw [pw] at LL
    nlinarith only [LL,D,mul_le_mul_of_nonneg_left M (Real.rpow_nonneg (norm_nonneg c) (p-1)),
      mul_le_mul_of_nonneg_left big cv]
  let K := Metric.closedBall (0:Space d) R
  have cont : ContinuousOn (objective P p w) K := by
    unfold objective
    apply continuousOn_of_dominated (bound:=envelope p R)
    · intro c _
      exact (((loss_continuous hp w).comp (continuous_id.sub continuous_const)).sub
        (loss_continuous hp w)).aestronglyMeasurable
    · intro c hc
      exact .of_forall fun x => bounded_increment hp hw.le (by simpa [K,Metric.mem_closedBall] using hc) x
    · exact envelope_integrable P R mq
    · apply Filter.Eventually.of_forall
      intro x
      have h : Continuous (fun c : Space d => loss p w (x-c)-loss p w x) :=
        ((loss_continuous hp w).comp (continuous_const.sub continuous_id)).sub continuous_const
      exact h.continuousOn
  have zero : (0:Space d)∈K := by simpa [K,Metric.mem_closedBall] using (by linarith : 0≤R)
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:Space d) R).exists_isMinOn ⟨0,zero⟩ cont
  refine ⟨x,fun y => ?_⟩
  by_cases inside : y∈K
  · exact hm inside
  · have out : R≤‖y‖ := le_of_not_ge (by simpa [K,Metric.mem_closedBall] using inside)
    have h0 := hm zero
    have : objective P p w 0=0 := by simp [objective]
    exact (h0.trans_eq this).trans (outside y out)

end SpatialPowerQuantiles
