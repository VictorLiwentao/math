module

public import Statements.SecondResearchRelease
public import Statements.SecondReleaseTowers
public import SolvedProblems.InformationFluctuationLimits
public import SolvedProblems.ProbabilitySimplexWidthCounterexample
public import SolvedProblems.IntegerDifferenceMajorization
public import SolvedProblems.UncountableClassesNoBorelHypergraph
public import SolvedProblems.MagnitudeFirstVariationClassification
public import SolvedProblems.FifthHarmonicDiskSelection
public import SolvedProblems.FiniteGaussianIntervalScores
public import SolvedProblems.BanachMagnitudeClassification
public import SolvedProblems.ProfiniteProjectiveCompleteness
public import SolvedProblems.PowerLociFiniteReduction

public section
noncomputable section
namespace SecondResearchRelease
open MeasureTheory Filter
open scoped Topology

theorem informationGap_proved : informationGap := by
  intro β hβ hβ'
  obtain ⟨M, ε, hε, models⟩ := InformationFluctuations.exact_counterexamples hβ hβ'
  refine ⟨M, ε, hε, fun n => ?_⟩
  obtain ⟨f, measurable, nonneg, prob, ⟨radial, convex⟩, var, gap⟩ := models n
  exact ⟨f, measurable, nonneg, prob, radial, convex, var, gap⟩

theorem simplexCounterexample_proved : simplexCounterexample :=
  ⟨ProbabilitySimplexMagnitude.K, ProbabilitySimplexMagnitude.counterexample⟩

theorem differenceMajorization_proved : differenceMajorization := by
  intro p nonneg total interval lc
  exact IntegerEntropy.difference_majorizes ⟨p, nonneg, total⟩ ⟨interval, lc⟩

theorem noBorelHypergraph_proved : noBorelHypergraph :=
  HypergraphProof.continuum_classes_without_borel_hypergraph

theorem ellipsoidEquality_proved : ellipsoidEquality := by
  intro n K compact nonempty convex e
  cases n with
  | zero =>
    have hz : e.val = 0 := Subsingleton.elim _ _
    have h := e.property
    simp [hz] at h
  | succ n => exact (VariationClassification.classification compact nonempty convex e).2.2

theorem diameterDiskMaximum_proved : diameterDiskMaximum :=
  ⟨FifthDisk.law, FifthDisk.explicit_maximum.1,
    FifthDisk.explicit_maximum.2.2.2.1, FifthDisk.explicit_maximum.2.2.2.2.1⟩

theorem noGaussianMixtureScore_proved : noGaussianMixtureScore := by
  intro α hα hα' s
  exact ShortestIntervalScore.no_finite_gaussian_score hα hα' s

theorem finiteDimensionCriterion_proved : finiteDimensionCriterion := by
  intro X _ _ _ negative
  exact (BanachMagnitude.compact_magnitude_classification negative).2

private theorem tower_action {B : Type} [PartialOrder B] {μ : B → ℝ}
    (k : ℕ) (T U : PowerLoci.Aut μ) (x : Levels B k) :
    PowerLoci.reduction k T U x = towerMap k T U x := by
  funext i j
  by_cases hi : i = 0 <;> by_cases hj : j = Fin.last (k+1) <;>
    simp [towerMap, PowerLoci.reduction, PowerLoci.unionAction, PowerLoci.diag_apply,
      PowerLoci.types, PowerLoci.tower_step, hi, hj]

theorem rootReduction_proved : rootReduction := by
  intro B _ _ _ μ zero T U tMass uMass tErg uErg k
  let t : PowerLoci.Aut μ := ⟨T, tMass⟩
  let u : PowerLoci.Aut μ := ⟨U, uMass⟩
  have iff := PowerLoci.power_reduction_iff zero k t u tErg uErg
  constructor
  · rintro ⟨R, mass, power⟩
    obtain ⟨e, inter⟩ := iff.mp ⟨⟨R, mass⟩, fun x => (power x).trans (tower_action k t u x).symm⟩
    exact ⟨e.toOrderIso, e.mass, inter⟩
  · rintro ⟨e, mass, inter⟩
    obtain ⟨R, power⟩ := iff.mpr ⟨⟨e, mass⟩, inter⟩
    exact ⟨R.toOrderIso, R.mass, fun x => (power x).trans (tower_action k t u x)⟩

namespace Towers
open ProfiniteGraph

private def readTerm {n : ℕ} : GTerm n → Term n
  | .var i => .var i
  | .one => .one
  | .mul a b => .mul (readTerm a) (readTerm b)
  | .inv a => .inv (readTerm a)

private theorem readTerm_eval {G : Type} [Group G] {n : ℕ} (a : GTerm n) (v : Fin n → G) :
    (readTerm a).eval v = a.eval v := by
  induction a <;> simp [readTerm, Term.eval, GTerm.eval, *]

private def readFormula : {n : ℕ} → GFormula n → Formula n
  | _, .eq a b => .eq (readTerm a) (readTerm b)
  | _, .neg a => .neg (readFormula a)
  | _, .conj a b => .and (readFormula a) (readFormula b)
  | _, .all a => .all (readFormula a)

private theorem readFormula_eval {G : Type} [Group G] {n : ℕ} (a : GFormula n) (v : Fin n → G) :
    (readFormula a).eval v ↔ a.eval v := by
  induction a <;> simp [readFormula, Formula.eval, GFormula.eval, readTerm_eval, *]

private def readStage (A : Table) : Stage := ⟨A.size, (inferInstance : Group A.Carrier)⟩

private def readTower (T : ProfiniteGraph.Tower) : SecondResearchRelease.Towers.Tower :=
  ⟨fun n => readStage (T.table n), T.bond, T.onto⟩

private theorem sigma_iff {X : Type} [TopologicalSpace X] (k : ℕ) (A : X → Prop) :
    sigma k A ↔ SigmaLevel k A := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih => simp only [sigma, SigmaLevel, ih]

theorem profiniteHardness_proved : profiniteHardness := by
  intro k
  obtain ⟨φ, _, hard⟩ := projective_complete_sigma k
  refine ⟨readFormula φ, ?_⟩
  intro A hA
  obtain ⟨f, continuous, bounded, reduces⟩ := hard A ((sigma_iff _ _).mp hA)
  refine ⟨fun x => readTower (f x), ?_, fun x => (bounded x).1, ?_⟩
  · intro x n
    have loc := ((ProfiniteGraph.Tower.cont_link n).comp continuous).continuousAt (x := x)
    have eq := loc (IsOpen.mem_nhds (isOpen_discrete ({(f x).link n} : Set ProfiniteGraph.Tower.Link)) rfl)
    filter_upwards [eq] with y hy
    have h : (f y).link n = (f x).link n := hy
    exact congrArg (fun l : ProfiniteGraph.Tower.Link =>
      (⟨readStage l.1, readStage l.2.1, l.2.2⟩ :
        (a : Stage) × (b : Stage) × (a.Carrier → b.Carrier))) h
  · intro x
    exact (reduces x).trans (readFormula_eval φ (Fin.elim0 : Fin 0 → (f x).limit)).symm

end Towers
end SecondResearchRelease
