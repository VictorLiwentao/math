module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Prod

/-! Five reader-facing propositions. This module depends only on mathlib.
The corresponding theorems in SolvedProblems.DecemberRelease connect each
proposition to the full proof packages and their additional conclusions. -/

@[expose] public section
noncomputable section
namespace DecemberRelease
open MeasureTheory Set Filter Metric
open scoped Topology RealInnerProductSpace ContDiff

/-! ## Small-scale magnitude in a single compact L¹ space -/

def signedRatios {X : Type} [MetricSpace X] (K : Set X) (t : ℝ) : Set ℝ :=
  {r | r = 0 ∨ ∃ (F : Finset X) (w : X → ℝ), (F : Set X) ⊆ K ∧
    let energy := ∑ i ∈ F, ∑ j ∈ F, w i * w j * Real.exp (-(t * dist i j))
    0 < energy ∧ r = (∑ i ∈ F, w i)^2 / energy}

def smallScaleMagnitude : Prop :=
  ∀ L : ℝ, 1 < L → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (K : Set (Lp ℝ 1 μ)), K.Countable ∧ IsCompact K ∧
    (∀ x, AccPt x (𝓟 K) ↔ x = 0) ∧
    (∀ t > 0, BddAbove (signedRatios K t)) ∧
    (∀ x r, IsCompact (K ∩ closedBall x r) ∧
      ∀ t > 0, BddAbove (signedRatios (K ∩ closedBall x r) t)) ∧
    Tendsto (fun t => sSup (signedRatios K t)) (𝓝[>] 0) (𝓝 L) ∧
    ∀ F : Finset (Lp ℝ 1 μ), (F : Set _) ⊆ K → F.Nonempty →
      Tendsto (fun t => sSup (signedRatios (F : Set (Lp ℝ 1 μ)) t)) (𝓝[>] 0) (𝓝 1)

/-! ## Location depth and moments -/

abbrev Plane := ℝ × ℝ
def law (f : Plane → ℝ) : Measure Plane := volume.withDensity (fun x => ENNReal.ofReal (f x))

-- The unit sphere picks one representative for each oriented normal ray.
def depth (P : Measure Plane) (x : Plane) : ℝ :=
  ⨅ u : sphere (0 : Plane) 1,
    P.real {y | u.val.1 * y.1 + u.val.2 * y.2 ≤ u.val.1 * x.1 + u.val.2 * x.2}

def moment (i j : ℕ) (x : Plane) : ℝ := x.1^i * x.2^j

def finiteMomentDepth : Prop :=
  ∀ k : ℕ, ∃ (f : ℝ → Plane → ℝ) (r : ℝ), 0 < r ∧
    (∀ s, |s| < r → ContDiff ℝ ∞ (f s) ∧ (∀ x, 0 < f s x) ∧
      IsProbabilityMeasure (law (f s)) ∧
      ∀ i j, i + j ≤ k → Integrable (moment i j) (law (f s))) ∧
    (∀ s t, |s| < r → |t| < r →
      (∀ x, depth (law (f s)) x = depth (law (f t)) x) ∧
      ∀ i j, i + j ≤ k →
        ∫ x, moment i j x ∂(law (f s)) = ∫ x, moment i j x ∂(law (f t))) ∧
    ∀ s t, |s| < r → |t| < r → law (f s) = law (f t) → s = t

/-! ## A density estimate on the closed ball -/

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def closedBallDensity : Prop :=
  ∀ (n : ℕ) (f : Euclidean (n+1) → ℝ),
    (∀ x, 0 ≤ f x) → Measurable f → UpperSemicontinuous f → (∀ x, f (-x) = f x) →
    (∀ x y, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (f x)^a * (f y)^b ≤ f (a • x + b • y)) →
    Integrable f → (∫ x, f x) = 1 →
    (∀ u, Integrable (fun x => ⟪u,x⟫^2 * f x)) →
    (∀ u, (∫ x, ⟪u,x⟫^2 * f x) = ‖u‖^2) →
    ∀ x, ‖x‖ ≤ Real.sqrt 3 →
      let d : ℝ := n+1
      Real.exp (-Real.sqrt ((d+1)*(d+2))) * f 0 ≤ f x

/-! ## Strict reversal of the magnitude inequality, for each real 1 < p ≤ 2 -/

def rectangle (a b : ℝ) : Set ℂ := {z | |z.re| ≤ a ∧ |z.im| ≤ b}

def planarMagnitude (p : ℝ) (K : Set ℂ) (t : ℝ) : ℝ :=
  sSup {r | r = 0 ∨ ∃ (n : ℕ) (z : Fin n → ℂ) (w : Fin n → ℝ),
    (∀ i, z i ∈ K) ∧ (∑ i, w i) = 1 ∧
    let normP := fun v : ℂ => (|v.re|^p + |v.im|^p)^(1 / p)
    let energy := ∑ i, ∑ j, w i * w j * Real.exp (-(t * normP (z i - z j)))
    0 < energy ∧ r = energy⁻¹}

def rectangleReversal : Prop :=
  ∀ p : ℝ, 1 < p → p ≤ 2 → ∃ e t : ℝ, 0 < e ∧ e < 1 ∧ 0 < t ∧
    {z | ∃ a ∈ rectangle (2-e) e, ∃ b ∈ rectangle e (2-e), z = (2:ℝ)⁻¹ • (a+b)} =
      rectangle 1 1 ∧
    planarMagnitude p (rectangle 1 1) t <
      Real.sqrt (planarMagnitude p (rectangle (2-e) e) t * planarMagnitude p (rectangle e (2-e)) t)

/-! ## Planar radial noise with an arbitrary independent signal law -/

def outputDensity (μ : Measure ℂ) (T : ℂ → ℂ) (g : ℝ → ℝ) (z : ℂ) :=
  ∫ x, g ‖z - T x‖ ∂μ

def planarRadialContraction : Prop :=
  ∀ (T : ℂ → ℂ), LipschitzWith 1 T → ∀ (μ : Measure ℂ), IsProbabilityMeasure μ →
    ∀ (g : ℝ → ℝ), (∀ r, 0 ≤ r → 0 ≤ g r) → AntitoneOn g (Ioi 0) →
      Integrable (fun z : ℂ => g ‖z‖) → (∫ z : ℂ, g ‖z‖) = 1 →
      let before := outputDensity μ id g
      let after := outputDensity μ T g
      (∫ z, before z) = (∫ z, after z) ∧
        ∀ b : ℝ, 0 ≤ b → (∫ z, max (before z - b) 0) ≤ ∫ z, max (after z - b) 0

end DecemberRelease
