module

public import SolvedProblems.DisclosureGraph
public import SolvedProblems.DisclosureCapacity
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section
namespace LinearDisclosure
open Module
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [FiniteDimensional K S]

/-- A strict converse on the Li–Sun graph, proved directly for every linear
encoder from the linear recovery and privacy conditions on message pairs.
The universal bound is uniform in the field and all finite block lengths. -/
theorem noise_rate_counterexample (M : V → Submodule K (S × Z)) (N : ℕ)
    (size : ∀ v, finrank K (M v) = N)
    (recovery : ∀ u v, (u,v) ∈ qualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v)
    (privacy : ∀ u v, (u,v) ∈ unqualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v → s = 0)
    (hz : 0 < finrank K Z) :
    (finrank K S : ℚ) / finrank K Z ≤ 5/9 ∧ (5/9 : ℚ) ≤ 14/25 ∧ (14/25 : ℚ) < 4/7 := by
  have bound := figure_six_noise_bound M N size recovery privacy
  have br : 9 * (finrank K S : ℚ) ≤ 5 * (finrank K Z : ℚ) := by exact_mod_cast bound
  have pos : 0 < (finrank K Z : ℚ) := by exact_mod_cast hz
  exact ⟨(div_le_iff₀ pos).mpr (by linarith),by norm_num,by norm_num⟩

/-- The source graph converse has parameters d=3 and ρ=5, with explicit
extremizers and universal lower bounds for walks and connected covers. -/
theorem graph_converse_value :
    (∀ n u v, (u,v) ∈ qualified → FigureSix.Walk n u v → 3 ≤ n) ∧
    ((1,5) ∈ qualified ∧ FigureSix.Walk 3 1 5) ∧
    (∀ C, C ⊆ qualified → ∀ u v, FigureSix.Cover C u v → 5 ≤ C.card) ∧
    (∃ C, C ⊆ qualified ∧ C.card = 5 ∧ FigureSix.Cover C 1 5) ∧
    ((5-1)*(3-1)/(5*3-1) : ℚ) = 4/7 := by
  exact ⟨FigureSix.shortest,FigureSix.distance_attained,FigureSix.cover_lower_set,
    ⟨FigureSix.selected 55,by decide,FigureSix.cover_witness⟩,by norm_num⟩

end LinearDisclosure
