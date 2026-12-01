module

public import SolvedProblems.BoxTrialFourierLine
public import SolvedProblems.BoxTrialTensor

@[expose] public section
noncomputable section
namespace BoxTrial
open Complex MeasureTheory Finset Real
open scoped FourierTransform RealInnerProductSpace

theorem fourier_tensor (f : Axis→ℝ→ℝ) (u : V) :
    𝓕 (fun x : V=>((∏k,f k (x k):ℝ):ℂ)) u=∏k,𝓕 (fun x=>(f k x:ℂ)) (u k) := by
  rw [Real.fourier_eq']
  simp_rw [line_fourier]
  rw [←integral_tensor]
  apply integral_congr_ae
  filter_upwards with x
  rw [prod_mul_distrib,ofReal_prod,smul_eq_mul]
  congr 1
  unfold phase multiplier
  rw [←Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  push_cast
  simp only [mul_assoc,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl;intro i _
  simp [Real.inner_apply];ring

theorem frequency_count {j : ℕ} (w : Fin j→Axis) (u : V) :
    (∏ k,multiplier (u k)^multiplicity w k)=∏ r,multiplier (u (w r)) := by
  simpa [multiplicity] using prod_fiberwise' univ w (fun k=>multiplier (u k))

theorem field_fourier {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {j : ℕ} (hj : j≤3) (w : Fin j→Axis) (u : V) :
    𝓕 (fun x=>(field a b w x:ℂ)) u=(∏ r,multiplier (u (w r)))*𝓕 (fun x=>(trial a b x:ℂ)) u := by
  unfold field trial
  rw [fourier_tensor,fourier_tensor,←frequency_count,←prod_mul_distrib]
  apply prod_congr rfl;intro k _
  exact plateau_fourier (hab k) (le_trans (by simpa [multiplicity] using (card_filter_le univ (fun r=>w r=k))) hj) _

theorem trial_continuous {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) : Continuous (trial a b) := by
  apply continuous_finsetProd;intro k _
  exact (plateau_continuous (hab k) (by decide : 0<3)).comp (PiLp.continuous_apply _ _ k)

/-- The actual five-dimensional tensor trial has volume and face terms and a uniformly
bounded third-order remainder on every positively dilated box. -/
theorem trial_face_estimate {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) :
    ∃ C : ℝ, ∀ t : ℝ, 1≤t →
    |trialEnergy (fun k=>t*a k) (fun k=>t*b k) - t^5*(∏ k,(b k-a k))
       - 6*t^4*(∑ k,∏ m∈({k}:Finset Axis)ᶜ,(b m-a m))|≤C*t^3 := by
  refine ⟨∑ s : Finset Axis, |coefficient tailEnergy (fun k=>b k-a k) s|,fun t ht=>?_⟩
  rw [energy_expansion hab (zero_le_one.trans ht)]
  have h:=expansion_remainder tailEnergy (fun k=>b k-a k) ht
  rw [total_tail_energy] at h
  convert h using 3 <;> ring
end BoxTrial
