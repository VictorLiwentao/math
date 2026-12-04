module

public import Statements.RadoFiniteSample
public import Statements.ResistanceDecisionTree
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Reader statements for papers 26–35. The two shared data types above describe
finite samples and adaptive query trees. Neither imports a solution. -/
@[expose] public section
noncomputable section
namespace FourthResearchRelease
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Cardinal UpperHalfPlane Matrix

/-! ## Two finite-sample discontinuities in L¹ -/
abbrev Ambient (L : ℝ) := Lp ℝ 1 (volume.restrict (Ioc (0 : ℝ) L))
def energy {X ι : Type} [MetricSpace X] [Fintype ι] (t : ℝ) (p : ι → X) (a : ι → ℝ) :=
  ∑ i, ∑ j, a i * a j * Real.exp (-(t * dist (p i) (p j)))
def magnitude {X : Type} [MetricSpace X] (t : ℝ) (K : Set X) :=
  sSup {r : ℝ | r = 0 ∨ ∃ (ι : Type) (_ : Fintype ι) (p : ι → X) (a : ι → ℝ),
    (∀ i, p i ∈ K) ∧ 0 < energy t p a ∧ r = (∑ i, a i)^2 / energy t p a}
def finiteStars : Prop :=
  ∃ (K : Set (Ambient 1)) (F : ℕ → Set (Ambient 1)), IsCompact K ∧ Convex ℝ K ∧
    (∀ m, (F m).Finite ∧ 0 ∈ F m ∧ F m ⊆ K) ∧
    Tendsto (fun m => hausdorffDist (F m) {0}) atTop (𝓝 0) ∧
    Tendsto (fun m => magnitude 1 (F m)) atTop (𝓝 (3/2)) ∧ magnitude 1 ({0} : Set (Ambient 1)) = 1
def sparseCollapse : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (K : Set (Ambient L)) (F : ℕ → Set (Ambient L)),
    IsCompact K ∧ Convex ℝ K ∧ (∀ m, (F m).Finite ∧ F m ⊆ K) ∧
    Tendsto (fun m => hausdorffDist (F m) {0}) atTop (𝓝 0) ∧
    ∀ t > 0, Tendsto (fun m => magnitude t (F m)) atTop (𝓝 (Real.exp (t*L/2))) ∧
      magnitude t K = Real.exp (t*L/2)

/-! ## Meromorphic weights on a finite Euclidean configuration -/
def finiteContinuation : Prop :=
  ∀ (n d : ℕ) (p : Fin (n+1) → EuclideanSpace ℝ (Fin d)), Function.Injective p →
    ∃ (M : ℂ → ℂ) (w : ℂ → Fin (n+1) → ℂ), Meromorphic M ∧ AnalyticAt ℂ M 0 ∧ M 0 = 1 ∧
      (∀ i, Meromorphic (fun z => w z i) ∧ AnalyticAt ℂ (fun z => w z i) 0) ∧
      (∀ z, M z = ∑ i, w z i) ∧ ∀ t : ℝ, 0 < t → ∀ i,
        (∑ j, Complex.exp (-(t*dist (p i) (p j)) : ℝ) * w t j) = 1

/-! ## Deterministic size of a Schatten norm -/
def spectralScale : Prop :=
  ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (h : H.IsHermitian) (a C δ p : ℝ),
    0 < n → 0 < a → 0 < C → 0 < p → a^2 < δ →
    (∀ i, |h.eigenvalues i| / Real.sqrt n ≤ C) → n*δ ≤ ∑ i, (|h.eigenvalues i| / Real.sqrt n)^2 →
    let s := (∑ i, |h.eigenvalues i|^p)^(p⁻¹) / (Real.sqrt n*(n : ℝ)^(p⁻¹))
    0 < ((δ-a^2)*a^p/C^2)^(p⁻¹) ∧ ((δ-a^2)*a^p/C^2)^(p⁻¹) ≤ s ∧ s ≤ C

/-! ## Positive Hausdorff gauge profiles -/
def profile (E : Set ℝ) : Set (ℝ → ℝ) :=
  {h | (Continuous h ∧ Monotone h ∧ (∀ r ≤ 0, h r = 0) ∧ ∀ r > 0, 0 < h r) ∧
    0 < (Measure.mkMetric (fun r => if r = ⊤ then ⊤ else ENNReal.ofReal (h r.toReal)) : Measure ℝ) E}
def profileCardinality : Prop := Cardinal.mk (Set.range profile) = 2 ^ Cardinal.continuum

/-! ## Failure of convexity above the Ball body threshold -/
abbrev Coordinates (k : ℕ) := ℝ × (Fin (k+1) → ℝ)
def ray {k : ℕ} (p : ℝ) (f : Coordinates k → ℝ) (v : Coordinates k) (r : ℝ) := r^(p-1)*f (r • v)
def ballBodyRange : Prop :=
  ∀ (k : ℕ) (β p : ℝ), (k+2 : ℝ) ≤ β → β-1 < p →
    ∃ f : Coordinates k → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ (∀ x, f (-x) = f x) ∧
      IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) ∧
      ConvexOn ℝ (Function.support f) (fun x => (f x)^(-(1/β))) ∧
      (∀ q > 0, ∀ v ≠ 0, IntegrableOn (ray q f v) (Ioi 0) ∧ 0 < ∫ r in Ioi 0, ray q f v r) ∧
      ¬Convex ℝ {v | (p * ∫ r in Ioi 0, ray p f v r)^(-(1/p)) ≤ 1}

/-! ## Identification from a product law -/
abbrev Law (α : Type) [Fintype α] := ↥(stdSimplex ℝ α)
abbrev Pair := Fin 3 × Fin 3
def forecastExtension : Prop :=
  ∀ (R : Type) (report : Law Pair → R) (V : R → Pair → ℝ),
    (∀ q a, (∑ z, V a z*q.val z) = 0 ↔ report q = a) → ∀ link : R → ℝ,
    ¬∀ (p : Law (Fin 3)) (q : Law Pair), (∀ z, q.val z = p.val z.1*p.val z.2) →
      link (report q) = (p.val 2-1/3)/((p.val 0-p.val 1)^2+1/6)

/-! ## Designated-edge queries -/
def reading {n : ℕ} (G : SimpleGraph (Fin n)) (ij : Fin n × Fin n) : ℝ := by
  classical
  let unit := fun u : Fin n → ℝ =>
    G.lapMatrix ℝ *ᵥ u = fun i => (if i = ij.1 then 1 else 0) - (if i = ij.2 then 1 else 0)
  exact if h : ∃ u, unit u then h.choose ij.1 - h.choose ij.2 else 0

def resistanceQueries : Prop :=
  ∀ (n : ℕ), 202 ≤ n → ∀ (s t : Fin n), s ≠ t →
    ∃ E ≤ 3*n, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (q : ℕ) (A : Ω → ResistanceQuery.Strategy (Fin n × Fin n) q),
      (∀ G : SimpleGraph (Fin n), G.Connected → Nat.card G.edgeSet = E →
        let correct := {w | ResistanceQuery.eval (A w) (reading G) = true ↔ G.Adj s t}
        MeasurableSet correct ∧ (2:ℝ)/3 ≤ μ.real correct) → n^2 < 9000000*q

/-! ## Rado selection and Boolean points on represented carriers -/
def represented (A : Type 1) :=
  ∃ (b : ZFSet.{0}) (f : A → ZFSet.{0}), Function.Injective f ∧ ∀ x, f x ∈ b
def radoSelection : Prop :=
  (∀ (J : Type 1), represented J → ∀ A : J → Type 1,
    (∃ (b : ZFSet.{0}) (f : (j : J) → A j → ZFSet.{0}), (∀ j, Function.Injective (f j)) ∧ ∀ j x, f j x ∈ b) →
    (∀ j, ∃ l : List (A j), ∀ x, x ∈ l) →
    ∀ c : RadoSelection.Sample J → (j : J) → A j → Prop,
      (∀ s j, j ∈ s → ∃! x, c s j x) →
      ∃ g : (j : J) → A j → Prop, (∀ j, ∃! x, g j x) ∧
        ∀ d : RadoSelection.Sample J, ∃ e : RadoSelection.Sample J, (∀ j ∈ d, j ∈ e) ∧
          ∀ j ∈ d, ∀ x, g j x ↔ c e j x) ↔
  ∀ (B : Type 1), represented B → ∀ [BooleanAlgebra B] [Nontrivial B],
    ∃ f : B → Bool, f ⊥ = false ∧ f ⊤ = true ∧
      (∀ x y, f (x ⊓ y) = (f x && f y)) ∧ ∀ x, f xᶜ = !(f x)

/-! ## A fixed-displacement bound for hyperbolic disk traces -/
def thickSurfaceBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [Group G] [MulAction G ℍ],
    (∀ g : G, Isometry (fun z : ℍ => g • z)) → (∀ (a : ℍ) (g h : G), g ≠ h → δ ≤ dist (g • a) (h • a)) →
    ∀ R : ℝ, 0 ≤ R → ∀ (m : ℕ) (p : Fin m → ℍ),
      (∀ S : Finset (Fin m), ∃ z : ℍ, ∀ i, i ∈ S ↔ sInf (Set.range fun g : G => dist (g • p i) z) ≤ R) →
      (m : ℝ) ≤ C*(1+R)

end FourthResearchRelease
