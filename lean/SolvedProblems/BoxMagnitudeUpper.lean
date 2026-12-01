module

public import SolvedProblems.BoxTrialAdmissible
public import SolvedProblems.BoxFourierPhysical
public import SolvedProblems.BoxMagnitudeGeometry

@[expose] public section
noncomputable section
namespace BoxSlice
open MeasureTheory FirstMagnitude Real Finset Set

theorem magnitude_le_trial {a b : Axis→ℝ} (hab : ∀k,a k≤b k) :
    64*π^2*magnitude (box a b) 1≤BoxTrial.trialEnergy a b := by
  have ui : Integrable (BoxTrial.trial a b) := BoxTrial.integrable_tensor (fun k=>BoxTrial.plateau_integrable (hab k) 0)
  have h:=BoxFourier.physical_upper (S:=box a b) (BoxTrial.trial a b) (fun _ w=>BoxTrial.field a b w)
    (BoxTrial.trial_continuous hab) ui (fun _ hx=>BoxTrial.trial_one hx)
    (fun _ _ w=>BoxTrial.field_integrable hab w) (fun _ _ w=>(BoxTrial.field_square hab w).1)
    (fun _ hj w ξ=>by
      have h := BoxTrial.field_fourier hab hj w ξ
      norm_num [BoxTrial.multiplier,BoxFourier.multiplier] at h ⊢
      exact h)
  simpa [BoxFourier.fieldEnergy,BoxTrial.trialEnergy,Real.norm_eq_abs] using h

theorem magnitude_upper_faces {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) :
    ∃ C : ℝ,∀ t : ℝ,1≤t→64*π^2*magnitude (box a b) t - t^5*volumeTerm a b -
      6*t^4*(∑k,area a b k)≤C*t^3 := by
  obtain ⟨C,ub⟩:=BoxTrial.trial_face_estimate hab
  refine ⟨C,fun t ht=>?_⟩
  have hp:=zero_lt_one.trans_le ht
  have upper:=magnitude_le_trial (fun k=>mul_le_mul_of_nonneg_left (hab k) hp.le)
  rw [←image_box a b hp,magn_scaled hp] at upper
  have trialBound:=(abs_le.mp (ub t ht)).2
  simp_rw [area_complement] at trialBound
  change _-t^5*volumeTerm a b-6*t^4*(∑ k,area a b k)≤_ at trialBound
  linarith only [upper,trialBound]
end BoxSlice
