module

public import SolvedProblems.InformationFluctuationLimits
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section
namespace InformationFluctuations
open Set MeasureTheory Real Filter
open scoped Topology

/-- A normalized log-concave Lebesgue density on real Euclidean space of dimension n+1. -/
structure InformationSource (n : ℕ) where
  density : Space n → ℝ
  measurable : Measurable density
  nonnegative : ∀x,0≤density x
  probability : IsProbabilityMeasure (densityMeasure density)
  logConcave : ConvexOn ℝ {x | 0<density x} (information density)
  integrable : Integrable (information density) (densityMeasure density)

def InformationSource.centered {n : ℕ} (s : InformationSource n) (x : Space n) : ℝ :=
  (information s.density x - ∫y,information s.density y ∂densityMeasure s.density)/sqrt (dim n)

def InformationSource.law {n : ℕ} (s : InformationSource n) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨densityMeasure s.density,s.probability⟩ : ProbabilityMeasure (Space n)) s.centered

/-- Weak convergence along a sequence of unbounded Euclidean dimensions. -/
def WeakInfoLimit (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (s : ∀ k, InformationSource (d k)),
    Tendsto d atTop atTop ∧ Tendsto (fun k => (s k).law) atTop (𝓝 μ)

/-- A centered density is a standard Gaussian times a log-concave factor if and only if
its log-density plus the Gaussian quadratic is concave on its positive support.
The factor is zero outside this convex support, allowing extended-real convex potentials. -/
def LimitTarget (μ : ProbabilityMeasure ℝ) : Prop :=
  (μ : Measure ℝ)=Measure.dirac 0 ∨ ∃ p : ℝ→ℝ, Measurable p ∧ (∀z,0≤p z) ∧
    (μ : Measure ℝ)=densityMeasure p ∧ Integrable id (μ : Measure ℝ) ∧
    (∫z,z ∂(μ : Measure ℝ))=0 ∧ ConcaveOn ℝ {z | 0<p z} (fun z => log (p z)+z^2/2)

end InformationFluctuations
