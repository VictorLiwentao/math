module

public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Mathematical statements for catalogue papers 36–45. All definitions here
use mathlib. The companion module gives the proofs and maps to the native packages. -/
@[expose] public section
noncomputable section
namespace FifthResearchRelease
open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

/-! ## Information of increasing coordinate prefixes -/
abbrev Row (j l : ℕ) := (ℝ × (Fin j → ℝ)) × (Fin l → ℝ)
abbrev Path (d : ℕ → ℕ) := (k : ℕ) → Row (d k) (d k)
abbrev Prefix (d : ℕ → ℕ) (k j l : ℕ) := ((i : Fin k) → Row (d i) (d i)) × Row j l

def takePrefix {d : ℕ → ℕ} {k j l : ℕ} (hj : j ≤ d k) (hl : l ≤ d k) (x : Path d) : Prefix d k j l :=
  (fun i => x i, ((x k).1.1, fun i => (x k).1.2 (Fin.castLE hj i)), fun i => (x k).2 (Fin.castLE hl i))
def density {X : Type} [MeasureSpace X] (f : X → ℝ) := volume.withDensity fun x => (Real.toNNReal (f x) : ℝ≥0∞)
def info {X : Type} (f : X → ℝ) (x : X) := -Real.log (f x)
def standard {X : Type} [MeasureSpace X] (f : X → ℝ) (x : X) :=
  (info f x - ∫ y, info f y ∂density f) / Real.sqrt (variance (info f) (density f))

def informationProcess : Prop :=
  ∃ (s d : ℕ → ℕ), s 0 = 0 ∧ (∀ k, s (k+1) = s k + 1 + 2*d k) ∧
    (∀ n : ℕ, 0 < n → ∃ k j l, j ≤ d k ∧ l ≤ j ∧ j ≤ l+1 ∧ s k+1+j+l = n) ∧
    ∃ (P : ProbabilityMeasure (Path d)) (f : ∀ k j l, Prefix d k j l → ℝ) (L : ProbabilityMeasure ℝ),
      (∀ k j l (hj : j ≤ d k) (hl : l ≤ j), j ≤ l+1 →
        (P.map (takePrefix hj (hl.trans hj)) : Measure (Prefix d k j l)) = density (f k j l) ∧
        Measurable (f k j l) ∧ (∀ x, 0 ≤ f k j l x) ∧ ConvexOn ℝ {x | 0 < f k j l x} (info (f k j l))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k j l, j ≤ d k → l ≤ j → j ≤ l+1 → N ≤ s k+1+j+l →
        |variance (info (f k j l)) (density (f k j l)) / ((s k+1+j+l : ℕ) : ℝ) - 1/4| < ε) ∧
      (∀ a : ℝ, ∀ v : ℝ≥0, (L : Measure ℝ) ≠ gaussianReal a v) ∧
      Tendsto (fun k => (P.map (takePrefix (k:=k) (j:=d k) (l:=d k) le_rfl le_rfl)).map
        (standard (f k (d k) (d k)))) atTop (𝓝 L)

/-! ## Moving segments and the magnitude of a compact set -/
def magnitude {X : Type} [MetricSpace X] (K : Set X) :=
  sSup {r : ℝ | ∃ (ι : Type) (_ : Fintype ι) (p : ι → X) (w : ι → ℝ), Function.Injective p ∧
    (∀ i, p i ∈ K) ∧ (∀ i, ∑ j, Real.exp (-dist (p i) (p j))*w j = 1) ∧ r = ∑ i, w i}
def movingSegments : Prop :=
  ∀ (X : Type) [MetricSpace X] (p : ℝ → X), Isometry p →
    ∀ q : ℕ → ℝ → X, (∀ j, Isometry (q j)) → ∀ a b : ℝ, a ≤ b →
    ∀ c d : ℕ → ℝ, (∀ j, c j ≤ d j) →
    Tendsto (fun j => hausdorffDist (q j '' Icc (c j) (d j)) (p '' Icc a b)) atTop (𝓝 0) →
    Tendsto (fun j => magnitude (q j '' Icc (c j) (d j))) atTop (𝓝 (magnitude (p '' Icc a b)))

/-! ## Escape of near-maximizers of population lens depth -/
def covers {X : Type} [MetricSpace X] (closed : Bool) (x a b : X) :=
  if closed then max (dist x a) (dist x b) ≤ dist a b else max (dist x a) (dist x b) < dist a b
open Classical in
def depth {X : Type} [MetricSpace X] [MeasurableSpace X] (c : Bool) (P : Measure X) (x : X) : ℝ :=
  ∫ a, ∫ b, if covers c x a b then (1 : ℝ) else 0 ∂P ∂P
def mix {X : Type} [MeasurableSpace X] (e : ℝ) (P Q : Measure X) :=
  P.withDensity (fun _ => ENNReal.ofReal (1-e)) + Q.withDensity (fun _ => ENNReal.ofReal e)
def escapes {X : Type} [MetricSpace X] [MeasurableSpace X] (c : Bool) (P : Measure X) (e : ℝ) :=
  ∃ (o : X) (Q : ℕ → Measure X) (x : ℕ → X), (∀ n, IsProbabilityMeasure (Q n)) ∧
    Tendsto (fun n => dist o (x n)) atTop atTop ∧
    Tendsto (fun n => let d := depth c (mix e P (Q n)); sSup (range d) - d (x n)) atTop (𝓝 0)
def fractions (c : Bool) : Set ℝ :=
  {e | e ∈ Icc 0 1 ∧ ∃ (X : Type) (_ : MetricSpace X) (m : MeasurableSpace X), m = borel X ∧
    Measurable (fun p : X × X => dist p.1 p.2) ∧ ∃ P : Measure X, IsProbabilityMeasure P ∧
    (c = false → ∀ᵐ x ∂P, ∀ᵐ a ∂P, ∀ᵐ b ∂P, covers false x a b ∨ covers false a b x ∨ covers false b x a) ∧ escapes c P e}
def lensBreakdown : Prop :=
  sInf (fractions true) = (5-Real.sqrt 21)/2 ∧ sInf (fractions false) = 1-Real.sqrt 3/2

/-! ## A three-outcome forecast -/
abbrev Point := ℝ × ℝ
def reports := Ioo 0 (1/4 : ℝ) ×ˢ Ioo 0 (1/4 : ℝ)
def laws : Set Point := {p | 0 < p.2 ∧ p.2 < 1/4 ∧ 0 < p.1 ∧ p.1 < 1/4+p.2/16}
def truth (p : Point) : Point := (2*p.1/(1+Real.sqrt (1+4*p.1*p.2)),p.2)
def mean (p : Point) (h : Point → ℝ) := p.1*h (1,0) + p.2*h (0,1) + (1-p.1-p.2)*h (0,0)
def score (q z : Point) := let u := q.1+q.2*q.1^2; 2*(u*z.1+q.2*z.2)-(u^2+q.2^2)
def forecastScores : Prop :=
  (∀ p ∈ laws, ∀ q ∈ reports, q ≠ truth p → mean p (score q) < mean p (score (truth p))) ∧
  (∀ U : Set Point, IsOpen U → U.Nonempty → U ⊆ reports →
    ¬∃ f g : ℝ → ℝ, ∀ q ∈ U, score q (0,0) = f q.1+g q.2) ∧
  ∀ (A B : Point → ℝ) (h : ℝ → ℝ), Function.Injective h → (∀ p ∈ laws, mean p B ≠ 0) →
    ¬∀ p ∈ laws, h (mean p A / mean p B) = (truth p).1

/-! ## Averaging an affine system against an invariant integer charge -/
def affineAverage : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (μ : Clopens X → ℤ), μ ⊤ = 1 → μ ⊥ = 0 →
  (∀ U D, Disjoint U D → μ (U ⊔ D) = μ U + μ D) →
  ∀ (G V C B : Type) [AddCommGroup B] [Fintype B] (gX : G → X → X) (hg : ∀ g, Continuous (gX g)),
    (∀ g (U : Clopens X), μ ⟨gX g ⁻¹' (U : Set X), U.isClopen.preimage (hg g)⟩ = μ U) →
    ∀ (gV : G → V → V) (n : C → ℕ) (v : (c : C) → Fin (n c) → V)
      (b : (c : C) → Fin (n c) → B) (H : (c : C) → AddSubgroup (Fin (n c) → B))
      (F : V → LocallyConstant X B), (∀ g i x, F (gV g i) x = F i (gX g x)) →
      (∀ c x, (fun j => F (v c j) x) - b c ∈ H c) →
      ∃ t : V → B, (∀ g i, t (gV g i) = t i) ∧ ∀ c, (fun j => t (v c j)) - b c ∈ H c

/-! ## Shattering by finite graph balls, and by smooth distance comparisons -/
def graphBalls : Prop :=
  ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
    ∃ p : Fin n → V, Function.Injective p ∧ ∀ s : Finset (Fin n), ∃ z : V, ∀ i,
      (i ∈ s → (G.dist z (p i) : ℝ) < 3/2) ∧ (i ∉ s → 3/2 < (G.dist z (p i) : ℝ))

def speed (f : ℂ → ℝ) (e : ℝ) (γ : ℝ → ℂ) (t : ℝ) :=
  let x := γ t
  let v := deriv γ t
  Real.sqrt (Real.exp (2*e*f x) * (⟪v,v⟫ - ⟪x,v⟫*⟪x,v⟫/(1+⟪x,x⟫)))
inductive PathCost (f : ℂ → ℝ) (e : ℝ) : ℂ → ℂ → ℝ → Prop
  | constant (p) : PathCost f e p p 0
  | leg (γ : ℝ → ℂ) (a b : ℝ) (h : a ≤ b) (smooth : ContDiff ℝ 1 γ) :
    PathCost f e (γ a) (γ b) (∫ t in a..b, speed f e γ t)
  | reverse {p q l} : PathCost f e p q l → PathCost f e q p l
  | append {p q r u v} : PathCost f e p q u → PathCost f e q r v → PathCost f e p r (u+v)
def pathDistance (f : ℂ → ℝ) (e : ℝ) (x y : ℂ) := sInf {l | PathCost f e x y l}
def planeComparisons : Prop :=
  ∃ (f : ℂ → ℝ) (e : ℝ) (p : ℕ → ℂ), 0 < e ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
    ∀ n (s : Finset (Fin n)), ∃ a b : ℂ, ∀ i : Fin n,
      (i ∈ s → pathDistance f e (p i) a < pathDistance f e (p i) b) ∧
      (i ∉ s → pathDistance f e (p i) b < pathDistance f e (p i) a)

/-! ## Graph automorphisms and accessible pointed graphs -/
def automorphisms {V : Type} (A : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {p | ∀ x y, A.Adj (p x) (p y) ↔ A.Adj x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {f g} hf hg := fun x y => (hf (g x) (g y)).trans (hg x y)
  inv_mem' {f} hf := fun x y => by simpa using (hf (f.symm x) (f.symm y)).symm
def frucht : Prop := ∀ (G : Type) [Group G], ∃ (V : Type) (A : SimpleGraph V), Nonempty (G ≃* automorphisms A)
def finiteChoice : Prop :=
  (∀ Y : Type, ∃ c : (F : {S : Set Y // S.Nonempty ∧ ∃ l : List Y, ∀ y, y ∈ S ↔ y ∈ l}) → Y,
    ∀ F, c F ∈ F.val) → frucht
def extensional {V : Type} (D : V → V → Prop) := ∀ x y, (∀ z, D x z ↔ D y z) → x = y
abbrev Below {V : Type} (D : V → V → Prop) (o : V) := {v // Relation.ReflTransGen D o v}
def weakFrucht : Prop :=
  frucht → ∀ (V : Type) (D : V → V → Prop) (o : V), (∀ v, Relation.ReflTransGen D o v) → extensional D →
    ∃ (W : Type) (E : W → W → Prop) (w : W) (π : W → V),
      (∀ z, Relation.ReflTransGen E w z) ∧ extensional E ∧
      (∀ x y (h : Below E x ≃ Below E y), (∀ a b, E (h a).val (h b).val ↔ E a.val b.val) →
        h ⟨x,.refl⟩ = ⟨y,.refl⟩ → x = y) ∧
      π w = o ∧ (∀ {x y}, E x y → D (π x) (π y)) ∧ ∀ x z, D (π x) z → ∃ y, E x y ∧ π y = z

/-! ## Uniqueness of a normalized Jack Lax eigenvector -/
def jackUniqueness : Prop :=
  ∀ (I A V W : Type) [Fintype I] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis I ℝ V) (shape : I → A) (parts : A → List ℕ) (row : I → ℕ),
    (∀ i, (parts (shape i)).Pairwise (· ≥ ·)) → Function.Injective (fun i => (shape i,row i)) →
    ∀ (α : ℝ), 0 ≤ α → ∀ (k : ℝ) (J : A → W), LinearIndependent ℝ J →
    ∀ (L : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W),
      (∀ i, L (b i) = (α * ((parts (shape i))[row i]?.getD 0 : ℕ) - row i) • b i) →
      (∀ i, C (b i) = J (shape i)) → ∀ x y, L x = k • x → L y = k • y → C x = C y → x = y
end FifthResearchRelease
