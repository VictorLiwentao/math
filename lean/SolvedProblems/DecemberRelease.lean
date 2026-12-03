module

public import Statements.DecemberRelease
public import SolvedProblems.CompactTractableMagnitudeGap
public import SolvedProblems.FiniteMomentDepthNonuniqueness
public import SolvedProblems.SharpRadiusSections
public import SolvedProblems.MadimanAllExponents
public import SolvedProblems.RadialMixtureMajorization

public section
namespace DecemberRelease
open MeasureTheory

theorem smallScaleMagnitude_proved : smallScaleMagnitude := by
  intro L hL
  obtain ⟨c, _, K, hK⟩ := OnePointGap.small_scale_gap L hL
  exact ⟨_, _, OnePointGap.joint c, K, hK⟩

theorem finiteMomentDepth_proved : finiteMomentDepth := FiniteMomentLaw.finite_moment_nonuniqueness

theorem closedBallDensity_proved : closedBallDensity := by
  intro n f nonneg meas usc even logConcave integrable mass secondMoment isotropic x hx
  have hf : IsotropicRadius.IsotropicDensity (n+1) f :=
    ⟨nonneg, meas, usc, even, logConcave, integrable, mass, secondMoment, isotropic⟩
  simpa [IsotropicRadius.level, show (1:ℝ)+1=2 by norm_num] using (IsotropicRadius.density_theorem hf x hx).1

private theorem magnitude_eq (p : ℝ) (K : Set ℂ) (t : ℝ) :
    planarMagnitude p K t = RectangleMagnitude.lpMagnitude p K t := by
  unfold planarMagnitude RectangleMagnitude.lpMagnitude RectangleMagnitude.pQuantity
  congr 1
  ext r
  simp [RectangleMagnitude.pRatios, RectangleMagnitude.lpNorm, FirstMagnitude.energy]

theorem rectangleReversal_proved : rectangleReversal := by
  intro p hp hp'
  obtain ⟨e, t, he, he', ht, mid, strict⟩ := RectangleMagnitude.all_exponents hp hp'
  refine ⟨e, t, he, he', ht, ?_, ?_⟩
  · simpa [rectangle, RectangleMagnitude.midpoints, RectangleMagnitude.rect, show (1:ℝ)+1=2 by norm_num] using mid
  · simp only [magnitude_eq]
    exact strict _ (Set.mem_insert ..)

theorem planarRadialContraction_proved : planarRadialContraction := by
  intro T hT μ hμ g hn ha hi hm
  exact (RadialMixture.planar_independent T hT μ ⟨hn, ha, hi⟩ hm).2.2.2

end DecemberRelease
