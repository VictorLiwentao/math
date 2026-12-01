module
public import SolvedProblems.MeromorphicFiniteMagnitude
@[expose] public section
noncomputable section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Matrix Complex
open scoped Topology
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuation in the canonical basis of point masses. Interpolation and mass characterize
the actual positive-scale data. Every vector realization of the point masses, in particular
their fixed-coordinate Sobolev realization, inherits the same meromorphic continuation. -/
theorem finite_distribution_continuation (p : ι→V d) (hp : Function.Injective p) (o : ι) :
    ∃ (M : ℂ→ℂ) (w : ℂ→ι→ℂ), Meromorphic M ∧ AnalyticAt ℂ M 0 ∧ M 0=1 ∧
      (∀ i,Meromorphic (fun z=>w z i) ∧ AnalyticAt ℂ (fun z=>w z i) 0) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (point : ι→E),
        Meromorphic (fun z=>∑ i,w z i • point i) ∧ AnalyticAt ℂ (fun z=>∑ i,w z i • point i) 0) ∧
      (∀ z,M z=∑ i,w z i) ∧
      ∀ t : ℝ,0<t→ M t=(FirstMagnitude.magnitude (Set.range p) t:ℂ) ∧
      (∀ i,(w t i).im=0) ∧ ∀ i,(∑ j,Complex.exp (-(t*dist (p i) (p j)):ℝ)*w t j)=1 := by
  obtain ⟨m,_,am,_⟩ := continuation p hp o
  have hz := real_det_eq p o 0
  rw [Complex.ofReal_zero] at hz
  have ne : (system p o 0).det≠0 := hz ▸ (by exact_mod_cast system_det_nonzero hp o (le_refl (0:ℝ)))
  have mer (i : ι) (z : ℂ) : MeromorphicAt (fun u=>weights p o u i) z :=
    (numerator_analytic p o i z).meromorphicAt.div (det_analytic _ (fun j k=>system_analytic p o j k z)).meromorphicAt
  have an (i : ι) : AnalyticAt ℂ (fun u=>weights p o u i) 0 :=
    (numerator_analytic p o i 0).div (det_analytic _ (fun j k=>system_analytic p o j k 0)) ne
  refine ⟨massFunction p o,weights p o,m,am,mass_zero p hp o,fun i=>⟨mer i,an i⟩,?_,fun _=>rfl,?_⟩
  · intro E _ _ point
    refine ⟨fun z=>MeromorphicAt.fun_sum (fun i _=>(mer i z).smul analyticAt_const.meromorphicAt),?_⟩
    exact Finset.analyticAt_fun_sum _ (fun i _=>(an i).smul analyticAt_const)
  · intro t ht
    refine ⟨(positive_data p hp o ht).1,fun i=>by rw [real_weights_eq];rfl,fun i=>?_⟩
    have h := congrFun (positive_interpolation p hp o ht) i
    change (∑ j,Real.exp (-(t*dist (p i) (p j)))*realWeights p o t j)=1 at h
    simpa only [real_weights_eq,←Complex.ofReal_exp,←Complex.ofReal_mul,←Complex.ofReal_sum,h,Complex.ofReal_one]
end EuclideanMeromorphic
