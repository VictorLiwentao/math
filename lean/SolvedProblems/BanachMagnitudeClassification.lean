module
public import SolvedProblems.BanachFiniteDimensionalMagnitude
public import SolvedProblems.BanachInfiniteDimensionalMagnitude
@[expose] public section
noncomputable section
namespace BanachMagnitude
open Set
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The three assertions of the dimensional characterization for a real Banach space of
negative type, stated using its signed finite-test definition of magnitude. -/
theorem compact_magnitude_classification (hn : distanceNegative X) :
    (FiniteDimensional ℝ X ↔ ∀ K : Set X,K.Nonempty → IsCompact K → BddAbove (ratios K 1)) ∧
    (FiniteDimensional ℝ X ↔ ∀ K : Set X,K.Nonempty → IsCompact K → Convex ℝ K → BddAbove (ratios K 1)) := by
  have finite (h : FiniteDimensional ℝ X) (K : Set X) (hk : IsCompact K) : BddAbove (ratios K 1) := by
    let := h
    exact finite_dimensional_compact_magnitude hn hk zero_lt_one
  have conv (h : ∀ K : Set X,K.Nonempty → IsCompact K → Convex ℝ K → BddAbove (ratios K 1)) :
      FiniteDimensional ℝ X := by
    by_contra inf
    obtain ⟨K,zero,hk,hc,diverges⟩ := infinite_dimensional_compact_convex inf
    exact diverges 1 zero_lt_one (h K ⟨0,zero⟩ hk hc)
  exact ⟨⟨fun h K _ hk => finite h K hk,fun h => conv (fun K ne hk _ => h K ne hk)⟩,
    ⟨fun h K _ hk _ => finite h K hk,conv⟩⟩
end BanachMagnitude
