module

public import Statements.FifthResearchRelease
public import SolvedProblems.LogConcaveProcessInformation
public import SolvedProblems.MovingSegmentMagnitude
public import SolvedProblems.LensMedianBreakdown
public import SolvedProblems.NonseparableForecast
public import SolvedProblems.AffineCompactPositive
public import SolvedProblems.HyperbolicBallCapacity
public import SolvedProblems.HyperbolicPlaneComparisons
public import SolvedProblems.FiniteFruchtPrinciples
public import SolvedProblems.WeakFruchtConjecture
public import SolvedProblems.JackLaxSpectralUniqueness

public section
noncomputable section
namespace FifthResearchRelease

theorem informationProcess_proved : informationProcess := by
  obtain ⟨lengths, P, f, B, L, v, _, laws, ratio, _, _, _, _, _, nonnormal, limit⟩ :=
    ProcessInformation.process_counterexample
  refine ⟨ProcessInformation.start, ProcessInformation.blockSize, rfl, ProcessInformation.start_succ,
    lengths, P, f, L, ?_, ratio, nonnormal, limit⟩
  intro k j l hj hl bal
  obtain ⟨eq, meas, pos, conc, _⟩ := laws k j l hj hl bal
  exact ⟨eq, meas, pos, conc⟩

theorem movingSegments_proved : movingSegments :=
  fun _ _ p h q hq _ _ hab _ _ hcd lim => SegmentMagnitude.moving_segments p h q hq hab hcd lim

private theorem fractions_eq (c : Bool) : fractions c = LensMedian.fractions c := by
  ext e
  constructor
  · rintro ⟨he, X, inst, m, borel, joint, P, prob, tie, escape⟩
    exact ⟨he, ⟨X, inst, m, borel, ⟨joint⟩, P, prob⟩, tie, escape⟩
  · rintro ⟨he, S, tie, escape⟩
    exact ⟨he, S.Carrier, S.metric, S.measurable, S.borelLaw, S.measurableDistance.meas, S.law, S.probability, tie, escape⟩

theorem lensBreakdown_proved : lensBreakdown := by
  unfold lensBreakdown
  rw [fractions_eq, fractions_eq]
  exact ⟨LensMedian.lens_median_breakdown.1.1, LensMedian.lens_median_breakdown.2.1⟩

theorem forecastScores_proved : forecastScores :=
  ⟨fun p hp => (NonseparableForecast.proper_scores p hp).2.2,
   NonseparableForecast.nowhere_separable, NonseparableForecast.no_ratio⟩

theorem affineAverage_proved : affineAverage := by
  intro X _ μ h1 h0 add G V C B _ _ gX hg inv gV n v b H F eq good
  let charge : AffineCompact.SignedCharge X := ⟨μ, h1, h0, add⟩
  exact charge.fixed_affine_solution gX hg inv gV n v b H F eq good

theorem graphBalls_proved : graphBalls := by
  intro n
  obtain ⟨inj, sh⟩ := SurfaceBallCapacity.graph_fixed_radius n
  exact ⟨_, inferInstance, _, SurfaceBallCapacity.Node.connected n, _, inj, sh⟩

private theorem cost_iff {f e x y l} : PathCost f e x y l ↔ ComparisonH2.ArcChain f e x y l := by
  constructor <;> intro h
  · induction h with
    | constant p => exact .constant p
    | leg γ a b hab hγ => exact .leg γ a b hab hγ
    | reverse _ ih => exact .reverse ih
    | append _ _ ih jh => exact .append ih jh
  · induction h with
    | constant p => exact .constant p
    | leg γ a b hab hγ => exact .leg γ a b hab hγ
    | reverse _ ih => exact .reverse ih
    | append _ _ ih jh => exact .append ih jh

theorem planeComparisons_proved : planeComparisons := by
  obtain ⟨f, e, he, smooth, compact, pos, _, _, _, sh⟩ :=
    ComparisonH2.hyperbolic_plane_comparisons 0 (η:=1) zero_lt_one
  have eq (x y : ℂ) : pathDistance f e x y = ComparisonH2.riemannianDist f e x y := by
    unfold pathDistance ComparisonH2.riemannianDist
    exact congrArg sInf (Set.ext fun _ => cost_iff)
  exact ⟨f, e, fun i => ComparisonH2.probe i, he, smooth, compact, pos, by simpa only [eq] using sh⟩

theorem finiteChoice_proved : finiteChoice :=
  fun choice G _ => FiniteFrucht.finite_choice_frucht choice G

theorem weakFrucht_proved : weakFrucht := by
  intro ft V D o acc ext
  obtain ⟨R⟩ := WeakFrucht.frucht_implies_cwf ft D o acc ext
  exact ⟨R.Carrier, R.E, R.root, R.proj, R.accessible, R.ext, fun x y h edges point =>
    R.isoExt x y ⟨⟨h,edges⟩,point⟩, R.decorates⟩

theorem jackUniqueness_proved : jackUniqueness :=
  fun _ _ _ _ _ _ _ _ _ b shape parts row sorted inj α pos k J indep L C diag const _ _ hx hy eq =>
    JackLaxUniqueness.jack_normalization_unique b shape parts row sorted inj α pos k J indep L C diag const hx hy eq

end FifthResearchRelease
