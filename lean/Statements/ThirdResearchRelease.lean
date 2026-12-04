module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull

/-! Reader statements for papers 16–25. The independent coercive stability statement
for microscopic weightings is in Statements.MicroscopicStabilityClaim. -/
@[expose] public section
noncomputable section
namespace ThirdResearchRelease
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology ContDiff ENNReal InnerProductSpace
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Relative Rényi divergence -/
def divergence {X : Type} [MeasurableSpace X] (ν : Measure X) (p : ℝ) (u : X → ℝ) :=
  if p = 1 then ∫ x, u x * Real.log (u x) ∂ν else Real.log (∫ x, (u x)^p ∂ν) / (p-1)

def normalizedAt {X : Type} [MeasurableSpace X] (ν : Measure X) (p d : ℝ) (u : X → ℝ) :=
  Measurable u ∧ (∀ x, 0 ≤ u x) ∧ Integrable u ν ∧ (∫ x, u x ∂ν) = 1 ∧
  (p ≠ 1 → Integrable (fun x => (u x)^p) ν) ∧
  (p = 1 → Integrable (fun x => u x * Real.log (u x)) ν) ∧ divergence ν p u = d

def powerLaw (n : ℕ) (a b : ℝ) : Measure (Euclidean (n+1)) :=
  let μ := volume.withDensity fun x : Euclidean (n+1) =>
    (Real.toNNReal ((1 + ‖x‖^b)^(-a)) : ℝ≥0∞)
  (μ univ)⁻¹ • μ

def renyiCutoff : Prop :=
  ∀ (n : ℕ) (a b s p q d : ℝ), 0 < b → 0 < a*b-(n+1) → 0 < s → 0 < p → p < q → 1 < q → 0 < d →
    let ν := powerLaw n a b
    (∃ C : ℝ, ∀ u : Euclidean (n+1) → ℝ, normalizedAt ν p d u →
      ConcaveOn ℝ {x | 0 < u x} (fun x => (u x)^s) →
      Integrable (fun x => (u x)^q) ν ∧ divergence ν q u ≤ C) ↔ q < s*(a*b-(n+1))

/-! ## Population and sample halfspace depth -/
abbrev Plane := ℝ × ℝ
def triangleLaw : Measure Plane := (2 : ℝ≥0∞) • volume.restrict
  {z | z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 ((1:ℝ)*(1-z.1/1))}
def directionDepth (μ : Measure Plane) (x : Plane) :=
  ⨅ u : sphere (0 : Plane) 1, μ.real {p | u.val.1*p.1 + u.val.2*p.2 ≤ u.val.1*x.1 + u.val.2*x.2}

def triangleIdentification : Prop :=
  ∀ (μ : Measure Plane) [IsProbabilityMeasure μ],
    (∀ x, directionDepth μ x = directionDepth triangleLaw x) → μ = triangleLaw

abbrev Axis := Fin 2 ⊕ Fin 2
abbrev Site := Fin 3 ⊕ (Fin 3 ⊕ Fin 3 × Fin 3)
abbrev Sample := Site → Axis → ℝ
def empiricalDepth (s : Sample) (x : Axis → ℝ) : ℝ := by
  classical
  let cap := fun u : Axis → ℝ => (Finset.univ.filter fun i : Site => dotProduct u x ≤ dotProduct u (s i)).card
  exact ((sInf {k : ℕ | ∃ u : Axis → ℝ, u ≠ 0 ∧ k = cap u} : ℕ) : ℝ) / Fintype.card Site

def offSampleMedian : Prop :=
  ∃ U : Set Sample, IsOpen U ∧ 0 < (Measure.pi fun _ : Site => Measure.pi fun _ : Axis => gaussianReal 0 1) U ∧
    ∀ s ∈ U, ∃ x, empiricalDepth s x = 5/15 ∧ (∀ i, s i ≠ x) ∧ ∀ y, y ≠ x → empiricalDepth s y < empiricalDepth s x

/-! ## Unit balls on the side-ten four-torus -/
abbrev Cover := WithLp 2 (ℂ × ℂ)
def lattice : (Fin 4 → ℤ) →+ Cover where
  toFun v := WithLp.toLp 2 (⟨10*(v 0:ℝ),10*(v 1:ℝ)⟩,⟨10*(v 2:ℝ),10*(v 3:ℝ)⟩)
  map_zero' := by apply WithLp.ofLp_injective 2; ext <;> simp <;> rfl
  map_add' := by intro x y; apply WithLp.ofLp_injective 2; ext <;> simp [mul_add] <;> rfl
abbrev Torus := Cover ⧸ lattice.range
def project (x : Cover) : Torus := x
def torusLength (f : Cover → ℝ) (x y : Torus) :=
  sInf {l : ℝ | ∃ γ : ℝ → Cover, ContDiff ℝ 1 γ ∧ project (γ 0) = x ∧ project (γ 1) = y ∧
    (∫ t in (0:ℝ)..1, Real.sqrt (1 + f (γ t)) * ‖deriv γ t‖) = l}

def torusShattering : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ f : Cover → ℝ, ContDiff ℝ ∞ f ∧
    (∃ b : Fin (k+1) → ℝ, (∀ j x, ‖iteratedFDeriv ℝ j.val f x‖ ≤ b j) ∧ ∑ j, b j < η) ∧
    (∀ z ∈ lattice.range, ∀ x, f (x+z) = f x) ∧ (∀ x, 0 ≤ f x) ∧
    ∃ p : ℕ → Torus, ∀ n (S : Finset (Fin n)), ∃ y, ∀ i : Fin n,
      (i ∈ S → torusLength f (p i.val) y < 1) ∧ (i ∉ S → 1 < torusLength f (p i.val) y)

/-! ## Random hulls and the lowest-mass halfspace through a point -/
def wet (μ : Measure (Euclidean d)) (t : ℝ) :=
  μ.real {x | (⨅ u : Euclidean d, μ.real {z | 0 ≤ ⟪u,z-x⟫_ℝ}) ≤ t}
def logDensity (S : Set ℕ) :=
  liminf (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, S.indicator (fun j : ℕ => (j:ℝ)⁻¹) n) / Real.log N) atTop

def wetLogarithmic : Prop :=
  ∀ (d : ℕ) (q : ℝ), 1 < q → ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
    [NullSingletonClass μ], 1 - 1/q ≤ logDensity {n : ℕ | 0 < n ∧
      (∫ P : Fin n → Euclidean d, μ.real (convexHull ℝ (Set.range P))ᶜ ∂Measure.pi (fun _ => μ)) ≤ C*wet μ (1/n)}

/-! ## Identification of shortest prediction intervals -/
def smoothModel (f : ℝ → ℝ) :=
  ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
    ∀ x, deriv (deriv (fun y => Real.log (f y))) x < -(1/2)
def intervalLength (α : ℝ) (f : ℝ → ℝ) :=
  sInf {L : ℝ | 0 ≤ L ∧ ∃ a : ℝ, α ≤ ∫ x in a..(a+L), f x}

def unidentifiableLength : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ (d : ℕ) (R : Type) (r : (ℝ → ℝ) → R) (V : R → Fin d → ℝ → ℝ),
    let φ := gaussianPDFReal 0 1
    (∀ j, Integrable (fun x => V (r φ) j x * φ x)) →
    (∀ f, smoothModel f → ∀ a, (∀ j, (∫ x, V a j x * f x) = 0) ↔ r f = a) →
    ∀ g : R → ℝ, ¬∀ f, smoothModel f → g (r f) = intervalLength α f

/-! ## The large-scale magnitude defect of two boxes -/
def prism (a b : ℝ) : Set (Euclidean 5) :=
  {z | a ≤ z 0 ∧ z 0 ≤ b ∧ ∀ i : Fin 4, 0 ≤ z i.succ ∧ z i.succ ≤ 1}
def magnitude (K : Set (Euclidean 5)) (t : ℝ) := sSup {r : ℝ | r = 0 ∨
  ∃ (n : ℕ) (p : Fin n → Euclidean 5) (a : Fin n → ℝ), (∀ i, p i ∈ K) ∧ (∑ i, a i) = 1 ∧
    let e := ∑ i, ∑ j, a i*a j*Real.exp (-(t*dist (p i) (p j)))
    0 < e ∧ r = e⁻¹}

def boxDefect : Prop :=
  let A := prism (-1) 0
  let B := prism 0 1
  Tendsto (fun t : ℝ => (magnitude (A∪B) t + magnitude (A∩B) t - magnitude A t - magnitude B t)/t^4)
    atTop (𝓝 (-(1/(96*Real.pi^2))))

/-! ## Finite support under a permutation group -/
def fixes {A : Type} (σ : Equiv.Perm A) (E : Finset A) := ∀ a ∈ E, σ a = a
def supported {A : Type} (G : Subgroup (Equiv.Perm A)) (S : Set A) : Prop :=
  ∃ E : Finset A, ∀ σ ∈ G, fixes σ E → ∀ a, σ a ∈ S ↔ a ∈ S
abbrev Power {A : Type} (G : Subgroup (Equiv.Perm A)) := {S : Set A // supported G S}
def hasMap {A : Type} (G : Subgroup (Equiv.Perm A)) (k : ℕ) :=
  ∃ F : (Fin k → Power G) → (Fin k → Power G),
    (∃ E : Finset A, ∀ σ ∈ G, fixes σ E → ∀ x y : Fin k → Power G,
      (∀ j, (y j).val = σ '' (x j).val) → ∀ j, (F y j).val = σ '' (F x j).val) ∧
    Function.Surjective F ∧ ¬Function.Injective F

def supportedPowers : Prop :=
  ∀ (A : Type) (G : Subgroup (Equiv.Perm A)), Infinite A →
    (∀ S : Set A, supported G S → S.Finite ∨ Sᶜ.Finite) →
    ((∃ k > 0, hasMap G k) ↔ ∀ k > 0, hasMap G k)

/-! ## The two-edge partition sum -/
def edgeValue {ι : Type} (a : ι → ℝ) (s : ℝ) := (2/s) * Real.log (∑' i, Real.exp (s*a i/2))
def edgeMonotonicity : Prop :=
  ∀ (ι : Type) [Nonempty ι] (a : ι → ℝ) (s t : ℝ), 0 < s → s ≤ t →
    Summable (fun i => Real.exp (s*a i/2)) → edgeValue a t ≤ edgeValue a s

end ThirdResearchRelease
