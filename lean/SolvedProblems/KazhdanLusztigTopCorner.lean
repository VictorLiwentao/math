module
public import SolvedProblems.KazhdanLusztigSquareZero

/-! The only possible obstruction in the bottom-killing corner of an
indecomposable is witnessed by a nonzero square-zero operator. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
open Module MvPolynomial
open scoped Classical

variable {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    {F : (ι → ℂ) →ₗ[ℂ] End ℂ V} {p : End ℂ V}

omit [Finite ι] in
theorem corner_iff (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) (p k : End ℂ V) :
    k ∈ corner F (1-p) ↔ k ∈ F.range ∧ p*k = 0 ∧ k*p = 0 := by
  change (k ∈ F.range ∧ (1-p)*k = k ∧ k*(1-p) = k) ↔ _
  rw [sub_mul,one_mul,mul_sub,mul_one]
  simp

theorem Summand.vanishes (s : Summand F p)
    (hi : ∀ k ∈ F.range, p*k = 0 → k*p = 0 → k*k = k → k = 0)
    (hs : ∀ k ∈ F.range, p*k = 0 → k*p = 0 → k*k = 0 → k = 0) :
    TopVanishes F p := by
  let J := corner F (1-p)
  have : FiniteDimensional ℂ F.range := LinearMap.finiteDimensional_range F
  have : FiniteDimensional ℂ J :=
    Submodule.finiteDimensional_of_le (show J ≤ F.range from fun _ h => h.1)
  have hmul {x y : End ℂ V} (hx : x ∈ J) (hy : y ∈ J) : x*y ∈ J := by
    obtain ⟨h₁,h₂,_⟩ := (corner_iff F p x).mp hx
    obtain ⟨h₃,_,h₄⟩ := (corner_iff F p y).mp hy
    exact (corner_iff F p _).mpr ⟨s.closed h₁ h₃,by rw [←mul_assoc,h₂,zero_mul],
      by rw [mul_assoc,h₄,mul_zero]⟩
  intro k hk
  apply reduced_zero J hmul _ _ _ ((corner_iff _ _ _).mpr (s.sandwich hk))
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := (corner_iff F p x).mp hx
    exact hi x h₁ h₂ h₃
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := (corner_iff F p x).mp hx
  exact hs x h₁ h₂ h₃

theorem supported {k p : End ℂ V} (hl : p*k = 0) (hr : k*p = 0) :
    (1-p)*k*(1-p) = k := by rw [sub_mul,one_mul,hl,sub_zero,mul_sub,mul_one,hr,sub_zero]

end KLMasks.Projection
