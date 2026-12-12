module
public import SolvedProblems.KazhdanLusztigBases
public import SolvedProblems.KazhdanLusztigOperatorSpace
public import Mathlib.LinearAlgebra.Determinant

/-! A polynomial detecting invertibility in a finite-dimensional space
of operators. The module they act on may have infinite dimension. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
open Module MvPolynomial
open scoped Classical

variable {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]

theorem det_polynomial [FiniteDimensional ℂ V] (A : End ℂ V)
    (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, eval x P = LinearMap.det (A + F x) := by
  let _ := Fintype.ofFinite ι
  let b := finBasis ℂ V
  let e := Pi.basisFun ℂ ι
  let mat := LinearMap.toMatrix b b
  let D := Matrix.of fun i j => C (mat A i j) + ∑ k : ι, X k * C (mat (F (e k)) i j)
  refine ⟨D.det,fun x => ?_⟩
  have h : (eval x).mapMatrix D = mat (A + F x) := by
    have hx : F x = ∑ k, x k • F (e k) := by
      have hu : ∑ k, x k • e k = x := by simpa [e] using e.sum_repr x
      conv => lhs; rw [←hu,map_sum]
      simp only [map_smul]
    ext i j
    simp [D,hx,map_sum,Matrix.sum_apply]
  rw [RingHom.map_det,h]
  exact LinearMap.det_toMatrix b _

theorem open_units [FiniteDimensional ℂ V] (A : End ℂ V)
    (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) (x₀ : ι → ℂ) (h : A + F x₀ = 1) :
    ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → Function.Bijective (A + F x) := by
  obtain ⟨P,hP⟩ := det_polynomial A F
  refine ⟨P,?_,fun x hx => ?_⟩
  · intro hz
    have he := hP x₀
    rw [hz,map_zero,h,map_one] at he
    exact zero_ne_one he
  rw [hP] at hx
  obtain ⟨u,hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
  rw [←hu]
  have hl : Function.LeftInverse (↑(u⁻¹) : End ℂ V) (↑u : End ℂ V) :=
    fun v => by rw [←Module.End.mul_apply,Units.inv_mul]; rfl
  have hr : Function.RightInverse (↑(u⁻¹) : End ℂ V) (↑u : End ℂ V) :=
    fun v => by rw [←Module.End.mul_apply,Units.mul_inv]; rfl
  exact ⟨hl.injective,hr.surjective⟩

end KLMasks.Projection
