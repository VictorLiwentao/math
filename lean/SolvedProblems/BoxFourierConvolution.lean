module
public import SolvedProblems.BoxFourierFeatures
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter
open scoped FourierTransform InnerProductSpace ComplexConjugate SchwartzMap ContDiff
theorem phase_neg {d} (x ξ : V d) : phase (-x) ξ=conj (phase x ξ) := by
  simpa [phase_zero] using phase_sub 0 x ξ
theorem phase_comm {d} (x ξ : V d) : phase x ξ=phase ξ x := by unfold phase;rw [real_inner_comm]
theorem fourier_phase {d} (f : V d→ℂ) (x : V d) :
    𝓕 f x=∫ ξ,phase (-x) ξ*f ξ := by
  have e := Real.fourierInv_eq_fourier_neg f (-x)
  rw [neg_neg,Real.fourierInv_eq'] at e;exact e.symm
theorem fourierInv_phase {d} (f : V d→ℂ) (x : V d) :
    𝓕⁻ f x=∫ ξ,phase x ξ*f ξ := by rw [Real.fourierInv_eq'];rfl
theorem fourier_convolve {d} (q η : V d→ℂ) (hq : Integrable q) (hη : Integrable η) (x : V d) :
    𝓕 (fun ξ => q ξ * 𝓕⁻ η ξ) x = ∫ y, η y * 𝓕 q (x-y) := by
  let F := fun (ξ y : V d) => (phase (-x) ξ*q ξ)*(phase ξ y*η y)
  have hf : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (hq.norm.mul_prod hη.norm).mono'
    · exact ((phase_measurable (-x)).aestronglyMeasurable.comp_fst.mul hq.aestronglyMeasurable.comp_fst).mul
        ((by unfold phase;fun_prop : Measurable (fun p : V d×V d => phase p.1 p.2)).aestronglyMeasurable.mul hη.aestronglyMeasurable.comp_snd)
    · exact ae_of_all _ fun p => by simp [F,Function.uncurry,norm_mul,phase_norm]
  rw [fourier_phase]
  calc
    _ = ∫ ξ, ∫ y,F ξ y := by
      apply integral_congr_ae;filter_upwards with ξ
      unfold F;rw [fourierInv_phase,integral_const_mul];ring
    _ = ∫ y, ∫ ξ,F ξ y := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae;filter_upwards with y
      rw [fourier_phase,←integral_const_mul]
      apply integral_congr_ae;filter_upwards with ξ
      unfold F
      rw [show -(x-y)=y-x by abel,phase_sub,phase_neg,phase_comm ξ y]
      ring
theorem exists_normalized_mollifier {d : ℕ} {δ : ℝ} (hδ : 0<δ) :
    ∃ η : V d→ℝ, (ContDiff ℝ ∞ η) ∧ HasCompactSupport η ∧ (∀ x,0≤η x) ∧
      (∫ x, η x)=1 ∧ Function.support η⊆Metric.closedBall 0 δ := by
  let b : ContDiffBump (0 : V d) := ⟨δ/2,δ,by positivity,by linarith⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,b.nonneg_normed,b.integral_normed,?_⟩
  rw [b.support_normed_eq];exact Metric.ball_subset_closedBall
end BoxFourier
