import DMM.RelativeResult
import DMM.GenericField
import DMM.HilbertResult
import DMM.TorsionResult
import DMM.LiftSmooth
import DMM.AnalyticModuli
import DMM.FamilyPrime

/-! The unconditional algebraic conclusions for the rational example,
for the concrete geometric generic fiber, and on one common rational
principal open. The obstruction is treated in GeometricReduction. -/
noncomputable section
namespace DMM
open Specialize Set Function

theorem rational_fiber :
    RegularFiber (0 : ℂ) ∧
    Relative.IntegralOfDimension (locus (onCurve (0 : ℂ))) 1 ∧
    (∀ n : ℕ, 13 ≤ n → Hilbert.function (DMM.Connected.ideal (0 : ℂ)) n + 180 = 40*n) ∧
    denseOnCurve (basefree_zero (AlgebraicClosure ℚ)) ∧
    ∀ {n : ℕ}, 0 < n → ∀ Y : Set (P3 ℂ), ClosedByForms Y →
      (projectiveMap 0 (basefree_zero ℂ))^[n] '' Y = Y →
      locus (onCurve 0) ⊆ Y → Y = univ :=
  ⟨regular_zero _, Relative.curve_dimension (regular_zero _), Hilbert.curve _,
    rational_curve_dense _, fun hn Y => rational_periodic_support hn Y⟩

theorem geometric_generic_fiber :
    RegularFiber Generic.parameter ∧
    Relative.IntegralOfDimension (locus (onCurve Generic.parameter)) 1 ∧
    denseOnCurve (regular_generic Generic.transcendental).free ∧
    2 ∈ Relative.specialDimensions (regular_generic Generic.transcendental).free ∧
    ∀ {n : ℕ}, 0 < n → ∀ Y : Set (P3 Generic.K), ClosedByForms Y →
      (projectiveMap Generic.parameter (regular_generic Generic.transcendental).free)^[n] '' Y = Y →
      locus (onCurve Generic.parameter) ⊆ Y → Y = univ := by
  have h := regular_generic Generic.transcendental
  obtain ⟨e⟩ := Generic.complex_model
  exact ⟨h,Relative.curve_dimension h,all_fibers_dense h.free,Relative.surface_witness h,
    fun hn Y => Transport.full_periodic_support e h.free hn Y⟩

def parameters (P : Polynomial ℚ) (K : Type*) [Field K] [CharZero K] : Set K :=
  {t : K | Polynomial.aeval t P ≠ 0}

lemma parameters_infinite {P : Polynomial ℚ} (hp : P.eval 0 ≠ 0)
    (K : Type*) [Field K] [CharZero K] : (parameters P K).Infinite := by
  have h : P ≠ 0 := fun e => hp (by rw [e,Polynomial.eval_zero])
  have c : (parameters P K)ᶜ ⊆ P.rootSet K := by
    intro t ht
    exact Polynomial.mem_rootSet.mpr ⟨h,not_not.mp ht⟩
  exact ((P.rootSet_finite K).subset c).infinite_compl.mono (by simp)

/-- On an infinite set of good parameters, even after deleting finitely
many conjugacy classes, a parameter remains. -/
theorem varies {S : Set ℂ} (hs : S.Infinite) (F : Set ℂ) (hf : F.Finite) :
    ∃ t ∈ S, BaseFree t ∧ ∀ s ∈ F, ¬ ProjectivelyConjugate s t := by
  obtain ⟨t,h,ht⟩ := (hs.sdiff (varying_moduli F hf)).nonempty
  exact ⟨t,h,Classical.byContradiction fun e => ht (.inl e),fun s hF e => ht (.inr ⟨s,hF,e⟩)⟩

theorem common_open :
    ∃ P : Polynomial ℚ, P.eval 0 ≠ 0 ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A], ∀ t : A,
      IsUnit (Polynomial.aeval t P) → Lift.Lifts Fz t ∧ Lift.Lifts Q t) ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      (parameters P K).Infinite ∧
      (MvPolynomial.vanishingIdeal K (FamilyIdeal.points (parameters P K))).IsPrime ∧
      ∀ t ∈ parameters P K, ∃ h : RegularFiber t,
        Relative.IntegralOfDimension (locus (onCurve t)) 1 ∧ denseOnCurve h.free) ∧
    ∀ F : Set ℂ, F.Finite → ∃ t ∈ parameters P ℂ, BaseFree t ∧
      ∀ s ∈ F, ¬ ProjectivelyConjugate s t := by
  obtain ⟨P,hp,good,lift⟩ := Lift.smooth_charts.{0}
  refine ⟨P,hp,lift,?_,varies (parameters_infinite hp ℂ)⟩
  intro K _ _ _
  have h : ∀ t ∈ parameters P K, RegularFiber t := by
    intro t ht
    obtain ⟨b,q,f⟩ := good K t ht
    exact regular_fiber b q f
  have hi := parameters_infinite hp K
  exact ⟨hi,FamilyIdeal.total_prime hi h, fun t ht =>
    ⟨h t ht,Relative.curve_dimension (h t ht),all_fibers_dense _⟩⟩
end DMM
