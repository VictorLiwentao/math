module

public import SolvedProblems.WetHullGeometry
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}
abbrev iid (μ : Measure (Space d)) (n : ℕ) := Measure.pi fun _ : Fin n => μ
def depth (μ : Measure (Space d)) (x : Space d) : ℝ :=
  ⨅ u : Space d, μ.real {z | 0 ≤ ⟪u,z-x⟫_ℝ}
def missChance (μ : Measure (Space d)) (n : ℕ) (x : Space d) : ℝ :=
  (iid μ n).real {P | x ∉ hull P}

def wetMass (μ : Measure (Space d)) (t : ℝ) := μ.real {x | depth μ x ≤ t}
def missingMass (μ : Measure (Space d)) (n : ℕ) := ∫ x, missChance μ n x ∂μ

end WetHull
