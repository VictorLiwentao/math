module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace BoxSobolev
open MeasureTheory Finset
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
def unit (d : ℕ) (i : Fin d) : Euclid d := EuclideanSpace.single i 1
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ordered coordinate derivative, including the value at order zero. -/
def coordinateDerivative {d j : ℕ} (u : Euclid d→F) (i : Fin j→Fin d) (x : Euclid d) : F :=
  iteratedFDeriv ℝ j u x (fun k => unit d (i k))

/-- The physical H³ energy with ordered coordinate derivatives and Lebesgue volume. -/
def physicalEnergy {d : ℕ} (u : Euclid d→F) : ℝ :=
  ∑ j∈Finset.range 4, (Nat.choose 3 j:ℝ)*∑ i : Fin j→Fin d, ∫ x, ‖coordinateDerivative u i x‖^2

end BoxSobolev
