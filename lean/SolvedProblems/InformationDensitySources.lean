module

public import SolvedProblems.InformationFiniteCurvature
public import SolvedProblems.InformationWeakAnchors
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
namespace InformationFluctuations.InformationSource
open Filter MeasureTheory Real Set InformationDensityLimits
open scoped ENNReal Topology
variable {n : ℕ} (s : InformationSource n)

theorem smoothed_measurable : Measurable s.smoothedDensity := by
  have mA : Measurable s.levelArg := measurable_const.add (measurable_const.mul measurable_id)
  exact (measurable_const.mul mA.neg.exp).mul (s.level_measurable.ennreal_toReal.comp mA)

theorem smoothed_nonneg (x : ℝ) : 0≤s.smoothedDensity x :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le) (s.level_nonnegative _)

theorem smoothed_log_concave : ConcaveOn ℝ {x|0<s.smoothedDensity x} (fun x=>log (s.smoothedDensity x)) := by
  let t := (sqrt (dim n))⁻¹
  let F (x : ℝ):=exp (t*x+t^2*log (s.smoothedDensity x))
  have shape : ConcaveOn ℝ _ F := s.exponential_profile_concave
  refine ⟨shape.1,?_⟩
  intro x hx y hy a b ha hb sum
  have pos : 0<a*F x+b*F y := by
    rcases ha.eq_or_lt with e|hp
    · subst a;simp_all [F,Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (exp_pos _)) (mul_nonneg hb (exp_pos _).le)
  have cm := shape.2 hx hy ha hb sum
  have lm:=strictConcaveOn_log_Ioi.concaveOn.2 (show F x∈Ioi 0 from exp_pos _) (show F y∈Ioi 0 from exp_pos _) ha hb sum
  simp only [smul_eq_mul] at cm lm ⊢
  have H:=lm.trans (Real.log_le_log pos cm)
  simp only [F,Real.log_exp] at H
  have H' : t^2*(a*log (s.smoothedDensity x)+b*log (s.smoothedDensity y))≤t^2*log (s.smoothedDensity (a*x+b*y)) := by linarith only [H]
  exact (mul_le_mul_iff_right₀ (show 0<t^2 by dsimp [t,dim];positivity)).mp H'

theorem smoothed_is_density : Density s.smoothedDensity := by
  let ν:=perturbLaw s.law ⟨exponentialLaw,exp_prob⟩ (sqrt (dim n))⁻¹
  have law : (ν : Measure ℝ)=densityMeasure s.smoothedDensity := s.smoothedDensity_law
  have prob : IsProbabilityMeasure (densityMeasure s.smoothedDensity) := law ▸ ν.property
  haveI := prob
  have int := (density_integrable s.smoothed_measurable s.smoothed_nonneg (fun _=>1)).mp (integrable_const (1:ℝ))
  have mass:=density_real_set s.smoothed_measurable s.smoothed_nonneg MeasurableSet.univ
  refine ⟨s.smoothed_nonneg,by simpa using int,by simpa using mass.symm,s.smoothed_log_concave⟩

end InformationFluctuations.InformationSource
