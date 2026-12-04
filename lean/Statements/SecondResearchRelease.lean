module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.GroupTheory.Perm.Fin

/-! Ten propositions from the second research release. All definitions here use mathlib alone.
The separate derivations specialize the original proof packages to these statements. -/
@[expose] public section
noncomputable section
namespace SecondResearchRelease
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology RealInnerProductSpace ENNReal

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
def law {E : Type} [MeasureSpace E] (f : E → ℝ) :=
  volume.withDensity fun x => (Real.toNNReal (f x) : ℝ≥0∞)

/-- Truncation can keep the information variance at precisely β times the dimension
while leaving a fixed positive gap between the standardized CDF and the normal CDF. -/
def informationGap : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → ∃ M ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
    ∃ f : Euclidean (n+1) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ IsProbabilityMeasure (law f) ∧
      (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
      let I := fun x => -Real.log (f x)
      ConvexOn ℝ {x | 0 < f x} I ∧ variance I (law f) = β * (n+1 : ℝ) ∧
        (gaussianReal 0 1).real (Iic M) + ε ≤
          (law f).real {x | (I x - ∫ y, I y ∂law f) / Real.sqrt (variance I (law f)) ≤ M}

def similarityEnergy {X : Type} [PseudoMetricSpace X] {n : ℕ}
    (t : ℝ) (z : Fin n → X) (a : Fin n → ℝ) :=
  ∑ i, ∑ j, a i * a j * Real.exp (-(t * dist (z i) (z j)))

def ratios {X : Type} [PseudoMetricSpace X] (S : Set X) (t : ℝ) : Set ℝ :=
  {r | r = 0 ∨ ∃ (n : ℕ) (z : Fin n → X) (a : Fin n → ℝ),
    (∀ i, z i ∈ S) ∧ (∑ i, a i) = 1 ∧ 0 < similarityEnergy t z a ∧ r = (similarityEnergy t z a)⁻¹}

abbrev SequenceL1 := lp (fun _ : ℕ => ℝ) 1
def firstIntrinsic (K : Set SequenceL1) : ℝ≥0∞ :=
  ⨆ (o : SequenceL1) (v : Finset SequenceL1),
    let S := {x | x ∈ K ∧ x-o ∈ Submodule.span ℝ (v : Set SequenceL1)}
    2 * ∑' j, ⨆ x : S, ⨆ y : S, ENNReal.ofReal (x.val j - y.val j)

/-- One compact convex witness violates the necessity direction at all positive scales. -/
def simplexCounterexample : Prop :=
  ∃ K : Set SequenceL1, IsCompact K ∧ Convex ℝ K ∧ firstIntrinsic K = ⊤ ∧
    (∀ t > 0, BddAbove (ratios K t) ∧ 1 ≤ sSup (ratios K t) ∧ sSup (ratios K t) ≤ Real.exp (2*t)) ∧
    Tendsto (fun t => sSup (ratios K t)) (𝓝[>] 0) (𝓝 1)

/-- Splitting every atom into two equal pieces gives the comparison vector. -/
def differenceMajorization : Prop :=
  ∀ p : ℤ → ℝ, (∀ i, 0 ≤ p i) → HasSum p 1 →
    (∀ i j k, i ≤ j → j ≤ k → 0 < p i → 0 < p k → 0 < p j) →
    (∀ i, p (i-1) * p (i+1) ≤ (p i)^2) →
    ∀ t : Finset (Bool × ℤ), ∃ s : Finset ℤ, s.card = t.card ∧
      ∑ j ∈ t, p j.2/2 ≤ ∑ i ∈ s, ∑' k, p (i+k) * p k

abbrev Cantor := ℕ → Bool
abbrev Vertex := (ℕ → ℕ) × Bool × Cantor
def noBorelHypergraph : Prop :=
  ∃ E : Vertex → Vertex → Prop, Equivalence E ∧ AnalyticSet {p : Vertex × Vertex | E p.1 p.2} ∧
    (∀ x, Nonempty ({y // E x y} ≃ Cantor)) ∧
    ∀ H : (n : ℕ) → Set (Fin n → Vertex), (∀ n, MeasurableSet (H n)) →
      ¬ ∀ x y, Relation.ReflTransGen
        (fun a b => ∃ n, ∃ t ∈ H n, ∃ i j : Fin n, t i = a ∧ t j = b) x y ↔ E x y

def support {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) := sSup ((fun x => ⟪u,x⟫) '' K)
def meanWidthNormalization {n : ℕ} (K : Set (Euclidean n)) (e : sphere (0 : Euclidean n) 1) :=
  let σ := (volume : Measure (Euclidean n)).toSphere
  (∫ u, support K u.val + support K (-u.val) ∂σ) / ∫ u, |⟪u.val,e.val⟫| ∂σ

def ellipsoidEquality : Prop :=
  ∀ (n : ℕ) (K : Set (Euclidean n)), IsCompact K → K.Nonempty → Convex ℝ K →
    ∀ e : sphere (0 : Euclidean n) 1,
      Tendsto (fun t : ℝ => (sSup (ratios K t)-1)/t) (𝓝[>] 0) (𝓝 (meanWidthNormalization K e / 2)) ↔
        ∃ (c : Euclidean n) (T : Euclidean n →ₗ[ℝ] Euclidean n), K = (fun x => c+x) '' (T '' closedBall 0 1)

def diskDepth (μ : Measure ℂ) (x : ℂ) :=
  (μ.prod μ).real {p | (p.1.re-x.re)*(p.2.re-x.re) + (p.1.im-x.im)*(p.2.im-x.im) ≤ 0}

def diameterDiskMaximum : Prop :=
  ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
    (⨆ x, diskDepth μ x) = (97199999:ℝ)/194400000 ∧
    ∀ x, diskDepth μ x = (97199999:ℝ)/194400000 ↔ x = 0

abbrev Interval := ℝ × ℝ
def length (I : Interval) := I.2-I.1
def covered (f : ℝ → ℝ) (I : Interval) := ∫ x in I.1..I.2, f x
def gaussianMixture (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ w p q : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < p i) ∧ (∑ i, w i) = 1 ∧
    ∀ x, f x = ∑ i, w i * (p i * gaussianPDFReal 0 1 (p i*x+q i))
def uniqueShortest (α : ℝ) (f : ℝ → ℝ) (I : Interval) : Prop :=
  0 < length I ∧ covered f I = α ∧
    ∀ J, 0 ≤ length J → length J ≤ length I → J ≠ I → covered f J < α

def noGaussianMixtureScore : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : Interval → ℝ → ℝ,
    ¬ ∀ f, gaussianMixture f → ∀ I, uniqueShortest α f I → ∀ J, 0 < length J →
      Integrable (fun x => s J x * f x) ∧ (J ≠ I → (∫ x, s I x * f x) < ∫ x, s J x * f x)

def finiteDimensionCriterion : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (∀ (n : ℕ) (z : Fin n → X) (a : Fin n → ℝ), (∑ i, a i) = 0 →
      ∑ i, ∑ j, a i * a j * dist (z i) (z j) ≤ 0) →
    (FiniteDimensional ℝ X ↔ ∀ K : Set X, K.Nonempty → IsCompact K → Convex ℝ K →
      BddAbove {r | ∃ (n : ℕ) (z : Fin n → X) (a : Fin n → ℝ), (∀ i, z i ∈ K) ∧
        (∑ i, a i) = 1 ∧ 0 < similarityEnergy 1 z a ∧ r = (similarityEnergy 1 z a)⁻¹})

/-- The finite product of event algebras in the root reduction, with equal masses on each level. -/
abbrev Levels (B : Type) (k : ℕ) := Fin (k+2) → Fin (k+2) → B
def meanMass {B : Type} {n : ℕ} (μ : B → ℝ) (f : Fin n → B) :=
  (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, μ (f i)
def towerMap {B : Type} (k : ℕ) (T U : B → B) (x : Levels B k) (i j : Fin (k+2)) : B :=
  let y := x i (finRotate (k+2) j)
  if j = Fin.last (k+1) then (if i = 0 then T else U) y else y

def rootReduction : Prop :=
  ∀ (B : Type) [PartialOrder B] [BoundedOrder B] [Nontrivial B] (μ : B → ℝ), μ ⊥ = 0 →
    ∀ T U : B ≃o B, (∀ x, μ (T x) = μ x) → (∀ x, μ (U x) = μ x) →
      (∀ x, T x = x → x = ⊥ ∨ x = ⊤) → (∀ x, U x = x → x = ⊥ ∨ x = ⊤) →
      ∀ k : ℕ, (∃ R : Levels B k ≃o Levels B k,
        (∀ x, meanMass (meanMass μ) (R x) = meanMass (meanMass μ) x) ∧
          ∀ x, (R : Levels B k → Levels B k)^[k+2] x = towerMap k T U x) ↔
        ∃ e : B ≃o B, (∀ x, μ (e x) = μ x) ∧ ∀ x, e (T x) = U (e x)

end SecondResearchRelease
