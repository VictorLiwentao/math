module

public import SolvedProblems.InformationLimitRealization
public import SolvedProblems.InformationNecessaryShape
public import SolvedProblems.InformationWeakCenter
public import SolvedProblems.InformationSourceMeans

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Real Filter InformationDensityLimits
open scoped Topology
theorem weak_info_center {μ : ProbabilityMeasure ℝ} (h : WeakInfoLimit μ) :
    Integrable id (μ : Measure ℝ) ∧ (∫x,x ∂(μ : Measure ℝ))=0 := by
  obtain ⟨d,s,grow,weak⟩:=h
  let t (n : ℕ):=shortStep (d n)
  let η : ProbabilityMeasure ℝ:=⟨exponentialLaw,exp_prob⟩
  let ν (n : ℕ):=perturbLaw (s n).law η (t n)
  let p (n : ℕ):=(s n).smoothedDensity
  have time : Tendsto t atTop (𝓝 0) := shortStep_limit.comp grow
  have nw : Tendsto ν atTop (𝓝 μ) := perturbLaw_converges weak η time
  have law (n : ℕ) : (ν n : Measure ℝ)=densityMeasure (p n) := (s n).smoothedDensity_law
  have mean (n : ℕ) := perturbed_mean (s n).law η (source_mean (s n)).1 exponential_integrable (t n)
  apply weak_mean_zero nw law (fun n=>(s n).smoothed_is_density) (fun n=>(s n).smoothed_measurable) (fun n=>(mean n).1)
  have eq (n : ℕ) : (∫x,x ∂(ν n : Measure ℝ))=t n*(∫y,y ∂(η : Measure ℝ)) := by
    rw [(mean n).2,(source_mean (s n)).2,zero_add]
  simpa only [eq,zero_mul] using time.mul_const (∫y,y ∂(η : Measure ℝ))

/-- The exact weak limits of centered information scaled by the square root of
dimension are the mass at zero and the centered standard-Gaussian densities
multiplied by arbitrary log-concave factors. -/
theorem weak_info_limit_iff {μ : ProbabilityMeasure ℝ} : WeakInfoLimit μ ↔ LimitTarget μ := by
  refine ⟨fun h=>?_,limit_target_realizable⟩
  obtain ⟨int,center⟩:=weak_info_center h
  obtain ⟨x,dirac⟩|⟨q,mq,nq,law,shape⟩:=necessary_gaussian_shape h
  · left
    simp only [dirac,integral_dirac] at center
    simpa [center] using dirac
  · exact Or.inr ⟨q,mq,nq,law,int,center,shape⟩
end InformationFluctuations
