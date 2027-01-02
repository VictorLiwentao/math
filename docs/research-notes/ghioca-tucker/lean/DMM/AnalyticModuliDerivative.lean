import DMM.AnalyticCone
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The transverse multiplier as an eigenvalue of the dual derivative. -/
noncomputable section
namespace DMM
open Function Set Module Topology Filter

abbrev ConeSpace := Fin 4 → ℂ
abbrev ConeTransform := ConeSpace ≃ₗ[ℂ] ConeSpace

def fixedLift : ConeSpace := vector (pole ℂ)
def quadricEq (v : ConeSpace) : ℂ := q (point v)
def transverse (t : ℂ) (v : ConeSpace) : ℂ := B t (point v)

lemma fixedLift_fixed (t : ℂ) : coneMap t fixedLift = fixedLift := by
  unfold fixedLift coneMap
  rw [point_vector,fixed]

lemma fixedLift_zero : quadricEq fixedLift = 0 := by
  simp [quadricEq,fixedLift,pole,q,point,vector]

lemma fixedLift_value (t : ℂ) : transverse t fixedLift = 26+t := by
  unfold fixedLift transverse
  rw [point_vector,multiplier]

lemma quadric_cone_identity (t : ℂ) :
    quadricEq ∘ coneMap t = quadricEq * transverse t := by
  funext x
  simp only [quadricEq,transverse,comp_apply,point_cone,normal,Pi.mul_apply]

theorem cone_differentiable (t : ℂ) : Differentiable ℂ (coneMap t) := by
  intro x
  have a : DiffLift (point (K := ℂ)) x := by
    dsimp only [DiffLift,point]
    exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩
  apply differentiableAt_pi.mpr
  exact vector_diff (quintic_diff (t := fun _ => t) (differentiableAt_const t) a)

theorem quadricEq_diff : Differentiable ℂ quadricEq := by
  unfold quadricEq q point
  fun_prop

set_option maxHeartbeats 6000000 in
theorem transverse_diff (t : ℂ) : Differentiable ℂ (transverse t) := by
  unfold transverse B
  dsimp only [b0,point,fx]
  fun_prop

def normalCovector : Dual ℂ ConeSpace := (fderiv ℂ quadricEq fixedLift).toLinearMap

theorem normalCovector_nonzero : normalCovector ≠ 0 := by
  let w : ConeSpace := ![0,0,0,1]
  let f (z : ℂ) := fixedLift + z • w
  have eq : quadricEq ∘ f = id := by
    funext z
    simp [quadricEq,q,point,f,fixedLift,vector,pole,w]
  have hz : f 0 = fixedLift := by simp [f]
  have h : HasDerivAt f w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add fixedLift)
  have d := (quadricEq_diff (f 0)).hasFDerivAt.comp_hasDerivAt (0:ℂ) h
  rw [eq,hz] at d
  have e : normalCovector w = 1 := d.unique (hasDerivAt_id _)
  intro bad
  rw [bad,LinearMap.zero_apply] at e
  exact zero_ne_one e

/-- This computation uses the full homogeneous derivative. -/
theorem normal_covariance (t : ℂ) (v : ConeSpace) :
    normalCovector (fderiv ℂ (coneMap t) fixedLift v) = (26+t) * normalCovector v := by
  have e := congrArg (fun f => fderiv ℂ f fixedLift) (quadric_cone_identity t)
  rw [fderiv_comp _ (quadricEq_diff _) (cone_differentiable _ _),
    fderiv_mul (quadricEq_diff _) (transverse_diff _ _),fixedLift_fixed,
    fixedLift_zero,fixedLift_value] at e
  have d := DFunLike.congr_fun e v
  change normalCovector _ = (0:ℂ) * fderiv ℂ (transverse t) fixedLift v + (26+t) * normalCovector v at d
  rwa [zero_mul, zero_add] at d

end DMM
