module
public import SolvedProblems.BanachGaussianWidthPosition
public import SolvedProblems.BanachDvoretzkySections
@[expose] public section
noncomputable section
namespace BanachMagnitude
open Set
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A single compact convex set containing zero has unbounded reciprocal finite-test
energies at every positive distance scale in any infinite-dimensional real Banach space. -/
theorem infinite_dimensional_compact_convex (h : ¬FiniteDimensional ℝ X) :
    ∃ K : Set X, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) :=
  sections_compact_obstruction (Dvoretzky.euclideanSections_of_largeWidth
    (fun _ hR => BanachEuclidean.unbounded_gaussian_width (X := X) h hR))

end BanachMagnitude
