module

public import SolvedProblems.DisclosureRows
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
namespace LinearDisclosure
open Module
/-- All finite block-length linear rates over the field, with zero included. -/
def rates (K : Type*) [Field K] : Set ℝ :=
  {r | r=0 ∨ ∃ s z N : ℕ, 0<z ∧ r=(s : ℝ)/z ∧
    ∃ M : V → Submodule K ((Fin s → K) × (Fin z → K)),
    (∀ v,finrank K (M v) = N) ∧
    (∀ u v,(u,v) ∈ qualified → ∀ a : Fin s → K,(a,(0 : Fin z → K)) ∈ M u ⊔ M v) ∧
    (∀ u v,(u,v) ∈ unqualified → ∀ a : Fin s → K,(a,(0 : Fin z → K)) ∈ M u ⊔ M v → a=0)}

theorem linear_noise_capacity (K : Type*) [Field K] : sSup (rates K) ≤ 5/9 ∧ (5/9 : ℝ) < 4/7 := by
  refine ⟨csSup_le ⟨0,Or.inl rfl⟩ ?_,by norm_num⟩
  rintro r (rfl | ⟨s,z,N,pos,rfl,M,hM,rec,priv⟩)
  · norm_num
  · have bound := figure_six_noise_bound M N hM rec priv
    simp only [Module.finrank_fin_fun] at bound
    have h : 9*(s:ℝ) ≤ 5*(z:ℝ) := by exact_mod_cast bound
    have zp : 0 < (z:ℝ) := by exact_mod_cast pos
    exact (div_le_iff₀ zp).mpr (by linarith)

end LinearDisclosure
