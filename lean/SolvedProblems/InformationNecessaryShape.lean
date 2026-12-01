module

public import SolvedProblems.InformationLimitIdentification
public import SolvedProblems.InformationDensitySources
public import SolvedProblems.InformationProfileLimit

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Filter InformationDensityLimits
open scoped Topology
theorem dirac_of_empty_bracket {μ : ProbabilityMeasure ℝ} (empty : ¬(bracket μ).Nonempty) :
    ∃x,(μ : Measure ℝ)=Measure.dirac x := by
  obtain ⟨x,hx⟩:=Measure.nonempty_support (μ:= (μ : Measure ℝ)) (by exact MeasureTheory.IsProbabilityMeasure.ne_zero _)
  have sing (y : ℝ) (hy : y∈(μ : Measure ℝ).support) : y=x := by
    rcases lt_trichotomy x y with h|rfl|h
    · exact (empty ⟨(x+y)/2,bracket_of_support hx hy (by linarith) (by linarith)⟩).elim
    · rfl
    · exact (empty ⟨(x+y)/2,bracket_of_support hy hx (by linarith) (by linarith)⟩).elim
  have eq : (id : ℝ→ℝ)=ᵐ[(μ : Measure ℝ)] (fun _=>x) := (show ∀ᵐ y ∂(μ : Measure ℝ),y∈(μ : Measure ℝ).support from Measure.support_mem_ae).mono sing
  exact ⟨x,by simpa using Measure.map_congr eq⟩

/-- Every nondegenerate weak limit admits a Lebesgue density whose log plus
the standard Gaussian quadratic is concave. This statement makes no a priori
regularity or strict-positivity assumption on the source densities. -/
theorem necessary_gaussian_shape {μ : ProbabilityMeasure ℝ} (h : WeakInfoLimit μ) :
    (∃x,(μ : Measure ℝ)=Measure.dirac x) ∨ ∃ q : ℝ→ℝ,Measurable q ∧ (∀x,0≤q x) ∧
      (μ : Measure ℝ)=densityMeasure q ∧ ConcaveOn ℝ {x|0<q x} (fun x=>log (q x)+x^2/2) := by
  by_cases ne:(bracket μ).Nonempty
  · right
    obtain ⟨d,s,grow,weak⟩:=h
    let t (n : ℕ):=shortStep (d n)
    let η : ProbabilityMeasure ℝ:=⟨exponentialLaw,exp_prob⟩
    let ν (n : ℕ):=perturbLaw (s n).law η (t n)
    let p (n : ℕ):=(s n).smoothedDensity
    have time : Tendsto t atTop (𝓝 0) := shortStep_limit.comp grow
    have nw : Tendsto ν atTop (𝓝 μ) := perturbLaw_converges weak η time
    have law (n : ℕ) : (ν n : Measure ℝ)=densityMeasure (p n) := (s n).smoothedDensity_law
    obtain ⟨q,mq,nq,μq,support,lim⟩:=identify_limit_density nw law (fun n=>(s n).smoothed_is_density)
      (fun n=>(s n).smoothed_measurable) ne
    refine ⟨q,mq,nq,μq,?_⟩
    apply InformationLimits.gaussian_curvature_of_profile (support ▸ bracket_convex μ) (fun n=>shortStep_pos (d n)) time
      (u:=fun n x=>log (p n x)) (D:=fun n=>{x|0<p n x})
    · intro x hx
      exact (lim x (support ▸ hx)).eventually (lt_mem_nhds hx)
    · exact fun n=>(s n).exponential_profile_concave
    · intro x hx
      exact (lim x (support ▸ hx)).log hx.ne'
  · exact Or.inl (dirac_of_empty_bracket ne)

end InformationFluctuations
