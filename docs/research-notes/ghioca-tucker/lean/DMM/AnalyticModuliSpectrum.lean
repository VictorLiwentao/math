import DMM.AnalyticModuliDerivative
import DMM.Moduli

/-! Normalized homogeneous conjugacy preserves the transverse eigenvalue
in the spectrum at a fixed lift, without any smoothness hypothesis on
the fixed-point scheme. -/
noncomputable section
namespace DMM
open Function Set Module

def ExactConjugacy (s t : ℂ) (A : ConeTransform) : Prop :=
  ∀ v : ConeSpace, coneMap s (A v) = A (coneMap t v)

def tangentSpectrum (s : ℂ) (v : ConeSpace) : Set ℂ :=
  {μ : ℂ | End.HasEigenvalue (fderiv ℂ (coneMap s) v).toLinearMap.dualMap μ}

theorem tangentSpectrum_finite (s : ℂ) (v : ConeSpace) :
    (tangentSpectrum s v).Finite :=
  End.finite_hasEigenvalue (fderiv ℂ (coneMap s) v).toLinearMap.dualMap

theorem differential_conjugacy {s t : ℂ} {A : ConeTransform}
    (h : ExactConjugacy s t A) (x : ConeSpace) :
    fderiv ℂ (coneMap s) (A fixedLift) (A x) = A (fderiv ℂ (coneMap t) fixedLift x) := by
  let a := A.toLinearMap.toContinuousLinearMap
  have e : coneMap s ∘ a = a ∘ coneMap t := funext h
  have d := congrArg (fun f => fderiv ℂ f fixedLift) e
  rw [fderiv_comp _ (cone_differentiable _ _) a.differentiableAt,
      fderiv_comp _ a.differentiableAt (cone_differentiable _ _), a.fderiv, a.fderiv] at d
  exact DFunLike.congr_fun d x

theorem spectral_transfer {s t : ℂ} {A : ConeTransform}
    (h : ExactConjugacy s t A) : 26 + t ∈ tangentSpectrum s (A fixedLift) := by
  let w := normalCovector.comp A.symm.toLinearMap
  have wn : w ≠ 0 := by
    intro bad
    apply normalCovector_nonzero
    apply LinearMap.ext; intro v
    have e := DFunLike.congr_fun bad (A v)
    change normalCovector (A.symm (A v)) = 0 at e
    rw [A.symm_apply_apply] at e
    exact e
  change End.HasEigenvalue (fderiv ℂ (coneMap s) (A fixedLift)).toLinearMap.dualMap (26+t)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,wn⟩
  apply LinearMap.ext; intro v
  obtain ⟨x,rfl⟩ := A.surjective v
  change normalCovector (A.symm (fderiv ℂ (coneMap s) (A fixedLift) (A x))) =
    (26+t) * normalCovector (A.symm (A x))
  rw [differential_conjugacy h,A.symm_apply_apply,A.symm_apply_apply]
  exact normal_covariance t x

theorem finite_exact_conjugacy {s : ℂ} (hs : BaseFree s) :
    {t : ℂ | ∃ A : ConeTransform, ExactConjugacy s t A}.Finite := by
  have hf := (finite_fixed_vectors hs).biUnion
    (t := tangentSpectrum s) (fun v _ => tangentSpectrum_finite s v)
  apply Set.Finite.of_injOn (f := fun t : ℂ => 26 + t) _ _ hf
  · rintro t ⟨A,hA⟩
    exact mem_iUnion₂.mpr ⟨A fixedLift,(hA fixedLift).trans (by rw [fixedLift_fixed]),
      spectral_transfer hA⟩
  · exact fun _ _ _ _ e => add_left_cancel e

end DMM
