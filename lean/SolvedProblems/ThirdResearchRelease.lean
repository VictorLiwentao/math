module

public import Statements.ThirdResearchRelease
public import SolvedProblems.RenyiPowerCutoff
public import SolvedProblems.TriangleDepthIdentification
public import SolvedProblems.PinchedFlatTorus
public import SolvedProblems.EvenDimensionalTukeyMedians
public import SolvedProblems.WetHullLogarithmic
public import SolvedProblems.ShortestIntervalIdentification
public import SolvedProblems.BoxMagnitudeCut
public import SolvedProblems.MicroscopicWeightingStability
public import SolvedProblems.ProjectivePermutation
public import SolvedProblems.SchattenEdgeMonotonicity

public section
noncomputable section
namespace ThirdResearchRelease

theorem renyiCutoff_proved : renyiCutoff := by
  intro n a b s p q d hb hk hs hp hpq hq hd
  have equiv := PowerTail.sharp_power_order_cutoff n hb hk hs hp hpq hq hd
  constructor
  · rintro ⟨C, bound⟩
    apply equiv.mp
    refine ⟨C, fun u h conc => bound u ?_ conc⟩
    exact ⟨h.measurable, h.nonnegative, h.integrable, h.normalized, h.power_integrable, h.entropy_integrable, h.prescribed⟩
  · intro sub
    obtain ⟨C, bound⟩ := equiv.mpr sub
    refine ⟨C, fun u h conc => bound u ?_ conc⟩
    obtain ⟨hm, hn, hi, h1, hp', he, hd'⟩ := h
    exact ⟨hm, hn, hi, h1, hp', he, hd'⟩

theorem triangleIdentification_proved : triangleIdentification :=
  fun μ _ h => TriangleDepthLaw.standard_triangle_identification μ h

theorem torusShattering_proved : torusShattering := by
  intro k η hη
  obtain ⟨f, smooth, small, periodic, pos, patterns⟩ := PinchedBalls.flat_torus_strict_units k hη
  exact ⟨f, smooth, small, periodic, pos, fun i => PinchedBalls.project (PinchedBalls.point i), patterns⟩

theorem offSampleMedian_proved : offSampleMedian := by
  obtain ⟨_, _, U, op, _, positive, med⟩ := EvenSimplexMedian.fifteen_point_gaussian_medians
  exact ⟨U, op, positive, fun s hs => (med s hs).2⟩

theorem wetLogarithmic_proved : wetLogarithmic := WetHull.logarithmic_wet_part

theorem unidentifiableLength_proved : unidentifiableLength :=
  fun _α h h' _d _R r V integrable equations g => ShortestInterval.no_length_link h h' r V integrable equations g

theorem boxDefect_proved : boxDefect := BoxSlice.adjacent_boxes

theorem microscopicStability_proved : MicroscopicWeighting.stability := MicroscopicWeighting.coercive_stability

theorem supportedPowers_proved : supportedPowers := by
  intro A G inf am
  have h := ProjectiveSupports.projectivePowers G ⟨inf, am⟩
  exact h.2.1.symm.trans h.2.2

theorem edgeMonotonicity_proved : edgeMonotonicity :=
  fun _ _ a _ _ hs hst finite => SchattenEdge.value_antitone a hs hst finite

end ThirdResearchRelease
