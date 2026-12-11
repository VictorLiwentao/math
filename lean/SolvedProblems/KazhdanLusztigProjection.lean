module
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Submodule.Ker

/-! The Schur complement argument of Proposition 5. The operators may be
an arbitrary family, for instance both module actions and degree projectors.
No finiteness assumption is needed in this step. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
variable {K U C ι : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup C] [Module K C]

def block (a : U →ₗ[K] U) (b : C →ₗ[K] U) (c : U →ₗ[K] C) (D : C ≃ₗ[K] C) :
    U × C →ₗ[K] U × C :=
  (a.coprod b).prod (c.coprod D.toLinearMap)

def project (b : C →ₗ[K] U) (D : C ≃ₗ[K] C) : U × C →ₗ[K] U :=
  LinearMap.fst K U C - (b.comp D.symm.toLinearMap).comp (LinearMap.snd K U C)

theorem project_left (b : C →ₗ[K] U) (D : C ≃ₗ[K] C) (x : U) :
    project b D (x,0) = x := by simp [project]

/-- A map commuting with all the operators is determined by its action
on a single nonzero vector whenever the commutant consists of scalars. -/
theorem scalar_zero (A : ι → U →ₗ[K] U)
    (scalar : ∀ f : U →ₗ[K] U, (∀ i x, f (A i x) = A i (f x)) → ∃ k : K, ∀ x, f x = k • x)
    (z : U) (nz : z ≠ 0) (f : U →ₗ[K] U)
    (comm : ∀ i x, f (A i x) = A i (f x)) (kills : f z = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := scalar f comm
  rw [h] at kills
  have hk : k = 0 := by
    by_contra ne
    apply nz
    rw [← inv_smul_smul₀ ne z, kills, smul_zero]
  simp [h,hk]

/-- The projection onto the first summand has kernel precisely the image
of the original map. Both off-diagonal blocks are allowed to be nonzero. -/
theorem complement (A : ι → U →ₗ[K] U) (B : ι → C →ₗ[K] C)
    (scalar : ∀ f : U →ₗ[K] U, (∀ i x, f (A i x) = A i (f x)) → ∃ k : K, ∀ x, f x = k • x)
    (z : U) (nz : z ≠ 0)
    (a : U →ₗ[K] U) (b : C →ₗ[K] U) (c : U →ₗ[K] C) (D : C ≃ₗ[K] C)
    (comm : ∀ i x y, block a b c D (A i x,B i y) =
      (A i (a x + b y), B i (c x + D y))) (kills : block a b c D (z,0) = 0) :
    (project b D).ker = (block a b c D).range ∧
    (∀ i x y, project b D (A i x,B i y) = A i (project b D (x,y))) ∧
    (∀ x y, block a b c D (0,D.symm (c x + D y)) = block a b c D (x,y)) := by
  have left (i : ι) (x : U) : a (A i x) = A i (a x) ∧ c (A i x) = B i (c x) := by
    simpa [block] using comm i x 0
  have right (i : ι) (y : C) : b (B i y) = A i (b y) ∧ D (B i y) = B i (D y) := by
    simpa [block] using comm i 0 y
  have inv (i : ι) (y : C) : D.symm (B i y) = B i (D.symm y) := by
    apply D.injective
    rw [D.apply_symm_apply,(right i _).2,D.apply_symm_apply]
  have hz : a z = 0 ∧ c z = 0 := by simpa [block] using kills
  have ha := scalar_zero A scalar z nz a (fun i x => (left i x).1) hz.1
  have vanish (x : U) : b (D.symm (c x)) = 0 := by
    apply scalar_zero A scalar z nz (b.comp (D.symm.toLinearMap.comp c)) _ _ x
    · intro i u
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,(left i u).2,inv,(right i _).1]
    · simp [hz.2]
  refine ⟨?_,?_,?_⟩
  · ext ⟨x,y⟩
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro h
      have e : x = b (D.symm y) := sub_eq_zero.mp h
      exact ⟨(0,D.symm y), by simp [block,e]⟩
    · rintro ⟨⟨u,v⟩,e⟩
      rw [←e]
      simp [block,project,ha,vanish]
  · intro i x y
    simp [project,inv,(right i _).1]
  · intro x y
    simp [block,ha,vanish]
end KLMasks.Projection
