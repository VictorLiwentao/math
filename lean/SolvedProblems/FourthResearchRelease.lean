module

public import Statements.FourthResearchRelease
public import SolvedProblems.FiniteSampleMagnitude
public import SolvedProblems.FiniteMagnitudeCollapse
public import SolvedProblems.MeromorphicEuclideanFinite
public import SolvedProblems.HermitianSchattenScale
public import SolvedProblems.HausdorffGaugeProfiles
public import SolvedProblems.SharpBallBodyRange
public import SolvedProblems.IndependentForecastExtension
public import SolvedProblems.ResistanceAdjacencyTheorem
public import SolvedProblems.RadoZFSet
public import SolvedProblems.FixedRadiusHyperbolicUpper

public section
noncomputable section
namespace FourthResearchRelease
open scoped UpperHalfPlane

theorem finiteStars_proved : finiteStars := by
  obtain ⟨compact, convex, _, levels, hd, lim, pt⟩ := SampleStar.finite_sample_discontinuity
  exact ⟨_, _, compact, convex, fun m => ⟨(levels m).1, (levels m).2.1, (levels m).2.2.1⟩, hd, lim, pt⟩

theorem sparseCollapse_proved : sparseCollapse := by
  intro L h
  obtain ⟨compact, convex, samples, hd, scale, _⟩ := SparseCube.finite_magnitude_collapse L h
  exact ⟨_, _, compact, convex, samples, hd, scale⟩

theorem finiteContinuation_proved : finiteContinuation := by
  intro n d p hp
  obtain ⟨M, w, hm, am, atZero, weights, _, total, eqs⟩ :=
    EuclideanMeromorphic.finite_distribution_continuation p hp 0
  exact ⟨M, w, hm, am, atZero, weights, total, fun t ht => (eqs t ht).2.2⟩

theorem spectralScale_proved : spectralScale :=
  fun _ _ h _ _ _ _ hn ha hc hp gap cap second => SchattenScale.typical_scale h hn ha hc hp gap cap second

theorem profileCardinality_proved : profileCardinality := CantorProfile.profile_cardinality

theorem ballBodyRange_proved : ballBodyRange := by
  intro k β p hb hp
  obtain ⟨_, _, _, w, cont, pos⟩ := SharpBallBody.positive_ball_body_counterexample k hb hp
  obtain ⟨⟨_, _, prob, _, even, _, convex, rays, _⟩, _, bad⟩ := w
  exact ⟨_, cont, pos, even, prob, convex, rays, bad⟩

theorem forecastExtension_proved : forecastExtension := by
  intro R report V ident link ext
  exact DependentForecast.no_dependent_extension report V ident link (fun p => ext p _ (fun _ => rfl))

theorem resistanceQueries_proved : resistanceQueries := by
  intro n hn s t st
  obtain ⟨E, bound, hard⟩ := ResistanceQuery.quadratic_lower hn s t st
  exact ⟨E, bound, fun _ _ μ _ q A ok => hard μ q A (fun G promised => ok G promised.1 promised.2.2)⟩

theorem radoSelection_proved : radoSelection := RadoSelection.pureSet_equivalence

theorem thickSurfaceBound_proved : thickSurfaceBound := by
  intro δ pos
  obtain ⟨C, cp, bound⟩ := QuotientBallTraces.thick_quotient_linear.{0} δ pos
  refine ⟨C, cp, ?_⟩
  intro G _ _ iso sep R nonneg m p sh
  let action : QuotientBallTraces.ThickAction G δ := ⟨pos, iso, sep⟩
  apply bound G action true R nonneg m (fun i => QuotientBallTraces.projectDeck G (p i))
  intro S
  obtain ⟨z, hz⟩ := sh S
  refine ⟨QuotientBallTraces.projectDeck G z, R, nonneg, le_rfl, fun i => ?_⟩
  rw [QuotientBallTraces.deck_project action]
  exact hz i

end FourthResearchRelease
