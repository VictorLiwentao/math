import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The abstract isomorphism used to test the geometric generic fiber.
It need not preserve the copy of the complex constants. It fixes ℚ and
carries the parameter to an element transcendental over ℚ. -/
noncomputable section
namespace DMM.Generic
open Cardinal
open scoped nonZeroDivisors
abbrev K := AlgebraicClosure (RatFunc ℂ)
def parameter : K := algebraMap (RatFunc ℂ) K RatFunc.X

theorem transcendental : Transcendental ℚ parameter := by
  have h : Transcendental ℂ parameter :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ) K).injective).mpr
      RatFunc.transcendental_X
  exact h.of_tower_top ℚ

theorem size : #K = 𝔠 := by
  have h : #(RatFunc ℂ) = 𝔠 := by
    rw [IsLocalization.cardinalMk (RatFunc ℂ) (Polynomial ℂ)⁰ le_rfl,
      Polynomial.cardinalMk_eq_max,mk_complex,max_eq_left aleph0_lt_continuum.le]
  apply le_antisymm
  · have hu := Algebra.IsAlgebraic.cardinalMk_le_max (RatFunc ℂ) K
    simpa only [lift_id,h,max_eq_left aleph0_lt_continuum.le] using hu
  · rw [← h]
    exact mk_le_of_injective (algebraMap (RatFunc ℂ) K).injective

theorem complex_model : Nonempty (K ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (size.symm ▸ aleph0_lt_continuum) (Cardinal.eq.mp (size.trans mk_complex.symm))

theorem image_transcendental (e : K ≃+* ℂ) :
    Transcendental ℚ (e parameter) := by
  intro h
  apply transcendental
  let f : K →ₐ[ℚ] ℂ := { e.toRingHom with commutes' := by intro r; simp }
  exact (isAlgebraic_algHom_iff f e.injective).mp h
end DMM.Generic
