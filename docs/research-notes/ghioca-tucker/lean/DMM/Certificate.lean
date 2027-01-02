import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

/-! Characteristic-zero transfer of maximal-minor certificates. Matrix sizes
and ranks in Table 1 are computed separately by exact finite-field arithmetic. -/
namespace DMM
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] [CharZero K]

/-- A maximal minor nonzero in the residue ring remains invertible in every
characteristic-zero field. We only need a ring hom to the residue ring. -/
theorem transfer_minor (M : Matrix I I ℤ) {p : ℕ}
    (hd : ((Int.castRingHom (ZMod p)).mapMatrix M).det ≠ 0) :
    Function.Injective (((Int.castRingHom K).mapMatrix M).mulVec) := by
  apply mulVec_injective_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  rw [← RingHom.map_det] at hd
  have hn : M.det ≠ 0 := fun h => hd (by rw [h,map_zero])
  change (M.det : K) ≠ 0
  exact_mod_cast hn

/-- Evaluating the selected rows at a common zero annihilates the degree-t
Veronese vector. Pure powers among its coordinates rule this out. -/
theorem exclude_zero {J : Type*} (M : Matrix I I ℤ) {p : ℕ}
    (hd : ((Int.castRingHom (ZMod p)).mapMatrix M).det ≠ 0)
    (v : I → K) (x : J → K) (t : ℕ)
    (pure : ∀ j, ∃ i, v i = x j ^ t)
    (rows : ((Int.castRingHom K).mapMatrix M).mulVec v = 0) :
    ∀ j, x j = 0 := by
  have ev : v = 0 := transfer_minor M hd (rows.trans (mulVec_zero _).symm)
  intro j
  obtain ⟨i, hi⟩ := pure j
  by_contra h
  apply pow_ne_zero t h
  rw [← hi,ev]
  rfl

end DMM
