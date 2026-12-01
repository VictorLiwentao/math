module

public import SolvedProblems.DiversityFineMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace PairConflictDiversity.Dissimilarity
open Set Finset Filter MeasureTheory
open scoped Topology
variable {I J : Type*} [Fintype I] [Fintype J]

def scaleLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure scaleLaw := ⟨by simp [scaleLaw,Real.volume_Ioc]⟩
def diversity (D : Dissimilarity I) := ∫ t, D.integrand t ∂scaleLaw

theorem measurable_integrand (D : Dissimilarity I) : Measurable D.integrand := by
  classical
  let mask (t : ℝ) (z : (I×I)×(I×I)) : Bool := if D.conflict t z.1 z.2 then true else false
  let read (m : (I×I)×(I×I) → Bool) := theta (fun i j => m (i,j)=true) D.weight
  have m : Measurable mask := by
    apply measurable_pi_lambda
    intro z
    by_cases h : z.1=z.2
    · simp [mask,conflict,h]
    · simp only [mask,conflict,h,ne_eq,not_false_eq_true,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  have eq (t : ℝ) : D.integrand t=read (mask t) := by simp [read,mask,integrand]
  exact (funext eq) ▸ (measurable_of_finite read).comp m

theorem integrable_integrand (D : Dissimilarity I) : Integrable D.integrand scaleLaw := by
  apply (integrable_const (∑ i,|D.weight i|)).mono' D.measurable_integrand.aestronglyMeasurable
  exact .of_forall fun t => by
    change ‖theta (D.conflict t) D.weight‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (theta_nonneg ..)]
    exact theta_bound _ _

theorem strict_of_fine {A : Dissimilarity I} {B : Dissimilarity J}
    (le : ∀ t,0<t → A.integrand t≤B.integrand t) (lt : A.fineScore<B.fineScore) :
    A.diversity<B.diversity := by
  have ae0 : ∀ᵐ t ∂scaleLaw, 0<t := (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1)
  have ale : A.integrand ≤ᵐ[scaleLaw] B.integrand := ae0.mono (fun t ht => le t ht)
  apply lt_of_le_of_ne (integral_mono_ae A.integrable_integrand B.integrable_integrand ale)
  intro eq
  have aeq := (integral_eq_iff_of_ae_le A.integrable_integrand B.integrable_integrand ale).mp eq
  obtain ⟨a,ha,au,av⟩ := A.fine
  obtain ⟨b,hb,bu,bv⟩ := B.fine
  let S := Set.Ioo (0:ℝ) (min a b)
  have incl : S⊆Set.Ioc (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.le.trans ((min_le_left ..).trans au)⟩
  have positive : scaleLaw S ≠ 0 := by
    rw [scaleLaw,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr incl,Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by simpa using lt_min ha hb))
  have bad : S⊆{t | ¬ A.integrand t=B.integrand t} := by
    intro t h e
    rw [av t h.1 (h.2.trans_le (min_le_left ..)),bv t h.1 (h.2.trans_le (min_le_right ..))] at e
    exact lt.ne e
  exact positive (measure_mono_null bad (ae_iff.mp aeq))

theorem strict_increase {A B : Dissimilarity I} (inc : ∀ i j, A.dist i j≤B.dist i j)
    {i j : I} (lt : A.dist i j<B.dist i j) : A.diversity<B.diversity :=
  strict_of_fine (fun t _ => integrand_mono inc t) (fine_strict inc lt)

theorem clone_invariance (D : Dissimilarity J) (f : I→J) (sur : Function.Surjective f) :
    (D.pullback f).diversity=D.diversity := by
  apply integral_congr_ae
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t h => D.pullback_eq f sur h.1

theorem relabel (D : Dissimilarity J) (e : I ≃ J) : (D.pullback e).diversity=D.diversity :=
  D.clone_invariance e e.surjective

end PairConflictDiversity.Dissimilarity
