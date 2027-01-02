import DMM.GermRing
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! The rational function field at a transcendental complex point admits
an embedding into the analytic local ring preserving evaluation. -/
namespace DMM
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable (K : Type*) [Field K] [Algebra K ℂ] (u : ℂ)

theorem polynomial_germ_lift (hu : Transcendental K u) :
    ∃ ι : Algebra.adjoin K {u} →+* holGerm u,
      (∀ a, holAt u (ι a) = (a : ℂ)) ∧
      ι ⟨u,Algebra.self_mem_adjoin_singleton K u⟩ = holId u ∧
      ∀ c : K, ι (algebraMap K (Algebra.adjoin K {u}) c) = holConst u (algebraMap K ℂ c) := by
  let : Algebra K (holGerm u) := ((holConst u).comp (algebraMap K ℂ)).toAlgebra
  let ev : holGerm u →ₐ[K] ℂ := ⟨holAt u, fun _ => rfl⟩
  let s : Algebra.adjoin K {u} := ⟨u,Algebra.self_mem_adjoin_singleton K u⟩
  let ι := Algebra.adjoin.evalOfTranscendental u hu (holId u)
  refine ⟨ι.toRingHom, ?_, ?_, fun c => ι.commutes c⟩
  · intro a
    obtain ⟨p,rfl⟩ := (algEquivOfTranscendental K u hu).surjective a
    change ev (Algebra.adjoin.evalOfTranscendental u hu (holId u) (aeval s p)) =
      (Algebra.adjoin K {u}).val (aeval s p)
    rw [Algebra.adjoin.evalOfTranscendental_aeval,← aeval_algHom_apply,← aeval_algHom_apply]
    rfl
  · change Algebra.adjoin.evalOfTranscendental u hu (holId u) s = _
    rw [← aeval_X (R:=K) s,Algebra.adjoin.evalOfTranscendental_aeval,aeval_X]

theorem rational_germ_lift (hu : Transcendental K u) :
    ∃ ι : K⟮u⟯ →+* holGerm u,
      (∀ a, holAt u (ι a) = (a : ℂ)) ∧
      ι (AdjoinSimple.gen K u) = holId u ∧
      ∀ c : K, ι (algebraMap K K⟮u⟯ c) = holConst u (algebraMap K ℂ c) := by
  obtain ⟨j,hj,hx,hc⟩ := polynomial_germ_lift K u hu
  let A := Algebra.adjoin K {u}
  have units (a : nonZeroDivisors A) : IsUnit (j a) := by
    apply holUnit
    rw [hj]
    intro e
    exact nonZeroDivisors.ne_zero a.2 (Subtype.ext e)
  let ι : K⟮u⟯ →+* holGerm u := IsLocalization.lift units
  have lifted (a : A) : ι (algebraMap A K⟮u⟯ a) = j a := IsLocalization.lift_eq units _
  refine ⟨ι,?_,?_,?_⟩
  case refine_2 =>
    exact (lifted ⟨u,Algebra.self_mem_adjoin_singleton K u⟩).trans hx
  case refine_3 =>
    intro c
    have he : algebraMap K K⟮u⟯ c = algebraMap A K⟮u⟯ (algebraMap K A c) :=
      IsScalarTower.algebraMap_apply K A K⟮u⟯ c
    rw [he,lifted,hc]
  have eq : (holAt u).comp ι = (K⟮u⟯.val.toRingHom : K⟮u⟯ →+* ℂ) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    apply RingHom.ext
    intro a
    change holAt u (ι (algebraMap A K⟮u⟯ a)) = (a : ℂ)
    rw [lifted, hj]
  exact fun x => DFunLike.congr_fun eq x
end DMM
