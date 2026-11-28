module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace EgorovFraction

open MeasureTheory ProbabilityTheory Set
universe u

/-- Incidence indices that escape a proposed ideal bound. -/
def missed {X : Type*} (a : X → Set ℕ) (C : Set ℕ) : Set X := {x | ¬ a x ⊆ C}

theorem missed_measurable {X : Type*} [MeasurableSpace X] {a : X → Set ℕ}
    (h : ∀ n, MeasurableSet {x | n ∈ a x}) (C : Set ℕ) : MeasurableSet (missed a C) := by
  classical
  have eq : missed a C = ⋃ n : ℕ, ⋃ (_ : n ∉ C), {x | n ∈ a x} := by
    ext x
    simp [missed,Set.subset_def]
    aesop
  rw [eq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => h n

/-- A test with at most q exceptional probability, on all probability spaces
in the given universe. -/
def Fraction (I : Set (Set ℕ)) (q : ℝ) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → Set ℕ), (∀ n, MeasurableSet {x | n ∈ a x}) → (∀ x, a x ∈ I) →
    ∃ C ∈ I, μ.real (missed a C) ≤ q

def Universal (I : Set (Set ℕ)) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → Set ℕ), (∀ n, MeasurableSet {x | n ∈ a x}) → (∀ x, a x ∈ I) →
    ∀ ε : ℝ, 0 < ε → ∃ C ∈ I, μ.real (missed a C) < ε

theorem geometric_bound {I : Set (Set ℕ)} (empty : ∅ ∈ I)
    (union : ∀ C ∈ I, ∀ D ∈ I, C ∪ D ∈ I) {q : ℝ} (hq : 0 ≤ q) (h : Fraction.{u} I q)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → Set ℕ) (meas : ∀ n, MeasurableSet {x | n ∈ a x}) (small : ∀ x, a x ∈ I) :
    ∀ n : ℕ, ∃ C ∈ I, μ.real (missed a C) ≤ q^n := by
  intro n
  induction n with
  | zero =>
    refine ⟨∅,empty,?_⟩
    simp
  | succ n ih =>
    obtain ⟨C,hC,bC⟩ := ih
    let R := missed a C
    by_cases hz : μ R = 0
    · exact ⟨C,hC,by change (μ R).toReal ≤ _; rw [hz,ENNReal.toReal_zero]; positivity⟩
    have : IsProbabilityMeasure (cond μ R) := cond_isProbabilityMeasure hz
    obtain ⟨D,hD,bD⟩ := h X (cond μ R) a meas small
    have mul := congrArg ENNReal.toReal (cond_mul_eq_inter (μ := μ) (missed_measurable meas C) (missed a D))
    rw [ENNReal.toReal_mul] at mul
    change (cond μ R).real (missed a D) * μ.real R = μ.real (R ∩ missed a D) at mul
    refine ⟨C ∪ D,union _ hC _ hD,?_⟩
    calc μ.real (missed a (C ∪ D)) ≤ μ.real (R ∩ missed a D) :=
           measureReal_mono fun _ hx => ⟨fun h => hx (h.trans subset_union_left),
             fun h => hx (h.trans subset_union_right)⟩
         _ = _ := mul.symm
         _ ≤ q * q^n := mul_le_mul bD bC measureReal_nonneg hq
         _ = _ := (pow_succ' q n).symm

/-- Kwela's fixed-fraction test at every strictly intermediate threshold.
A residual probability ≤ q corresponds to covered probability ≥ 1−q. -/
theorem fixed_fraction_iff {I : Set (Set ℕ)} (empty : ∅ ∈ I)
    (union : ∀ C ∈ I, ∀ D ∈ I, C ∪ D ∈ I) {q : ℝ} (pos : 0 < q) (lt : q < 1) :
    Fraction.{u} I q ↔ Universal.{u} I := by
  constructor
  · intro h X _ μ _ a meas small ε e
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one e lt
    obtain ⟨C,hC,b⟩ := geometric_bound empty union pos.le h μ a meas small n
    exact ⟨C,hC,b.trans_lt hn⟩
  · intro h X _ μ _ a meas small
    obtain ⟨C,hC,b⟩ := h X μ a meas small q pos
    exact ⟨C,hC,b.le⟩

/-- Absolute-error form on an arbitrary finite measure, including the zero measure. -/
theorem arbitrary_finite {I : Set (Set ℕ)} (empty : ∅ ∈ I)
    (union : ∀ C ∈ I, ∀ D ∈ I, C ∪ D ∈ I) {q : ℝ} (pos : 0 < q) (lt : q < 1)
    (h : Fraction.{u} I q) {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a : X → Set ℕ) (meas : ∀ n, MeasurableSet {x | n ∈ a x}) (small : ∀ x, a x ∈ I)
    {ε : ℝ} (e : 0 < ε) : ∃ C ∈ I, μ.real (missed a C) < ε := by
  by_cases hz : μ univ = 0
  · refine ⟨∅,empty,lt_of_le_of_lt ?_ e⟩
    simpa [Measure.real,hz] using (measureReal_mono (μ := μ) (subset_univ (missed a ∅)))
  have mass : 0 < μ.real univ := ENNReal.toReal_pos hz (measure_ne_top μ _)
  have : IsProbabilityMeasure (cond μ univ) := cond_isProbabilityMeasure hz
  obtain ⟨C,hC,hb⟩ := (fixed_fraction_iff empty union pos lt).mp h X (cond μ univ) a meas small
    (ε / μ.real univ) (div_pos e mass)
  have mul := congrArg ENNReal.toReal
    (cond_mul_eq_inter (μ := μ) (s := univ) MeasurableSet.univ (missed a C))
  rw [ENNReal.toReal_mul,Set.univ_inter] at mul
  exact ⟨C,hC,mul.ge.trans_lt ((lt_div_iff₀ mass).mp hb)⟩

end EgorovFraction
