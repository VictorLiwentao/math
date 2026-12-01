module

public import SolvedProblems.InformationWeakInterior
public import Mathlib.Analysis.Convex.Measure

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open MeasureTheory Set Filter Real InformationFluctuations
open scoped Topology ENNReal
theorem bracket_of_support {μ : ProbabilityMeasure ℝ} {u x v : ℝ}
    (hu : u∈(μ : Measure ℝ).support) (hv : v∈(μ : Measure ℝ).support) (ux : u<x) (xv : x<v) :
    x∈bracket μ := by
  let b:=(u+x)/2
  let c:=(x+v)/2
  have ub : u<b := by dsimp [b];linarith
  have bx : b<x := by dsimp [b];linarith
  have xc : x<c := by dsimp [c];linarith
  have cv : c<v := by dsimp [c];linarith
  refine ⟨u-1,b,c,v+1,by linarith,bx,xc,by linarith,?_,?_⟩
  · exact (Measure.mem_support_iff_forall u).mp hu _ (Ioo_mem_nhds (by linarith) ub)
  · exact (Measure.mem_support_iff_forall v).mp hv _ (Ioo_mem_nhds cv (by linarith))

theorem bracket_full {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)] :
    (μ : Measure ℝ) (bracket μ)ᶜ=0 := by
  let S:=(μ : Measure ℝ).support
  let lo:={x | IsLeast S x}
  let hi:={x | IsGreatest S x}
  have l : lo.Subsingleton := fun _ hx _ hy=>IsLeast.unique hx hy
  have r : hi.Subsingleton := fun _ hx _ hy=>IsGreatest.unique hx hy
  have sub : (bracket μ)ᶜ⊆Sᶜ∪(lo∪hi) := by
    intro x hx
    by_cases h:x∈S
    · apply Or.inr
      by_cases low:∃u∈S,u<x
      · right;refine ⟨h,?_⟩
        intro v hv
        by_contra! xv
        obtain ⟨u,hu,ux⟩:=low
        exact hx (bracket_of_support hu hv ux xv)
      · left;exact ⟨h,fun u hu=>le_of_not_gt fun ux=>low ⟨u,hu,ux⟩⟩
    · exact Or.inl h
  exact measure_mono_null sub (measure_union_null (Measure.measure_compl_support)
    ((l.countable.union r.countable).measure_zero _))

theorem dominated_measure {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    {M : ℝ} (above : ∀ᶠ n in atTop,∀x,p n x≤M) :
    (μ : Measure ℝ)≤(ENNReal.ofReal M) • volume := by
  let ρ : Measure ℝ := (ENNReal.ofReal M) • volume
  haveI : Measure.OuterRegular ρ := Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  intro S
  change (μ : Measure ℝ) S ≤ ρ S
  rw [S.measure_eq_iInf_isOpen ρ]
  exact le_iInf fun U=>le_iInf fun sub=>le_iInf fun op=>(measure_mono sub).trans (dominated_open weak law above U op)

theorem bracket_boundary_null {μ : ProbabilityMeasure ℝ} {M : ℝ} (hd : (μ : Measure ℝ)≤(ENNReal.ofReal M) • volume)
    {T : Set ℝ} (cv : Convex ℝ T) : (μ : Measure ℝ) (frontier T)=0 :=
  nonpos_iff_eq_zero.mp ((hd _).trans_eq (by simp [cv.addHaar_frontier volume]))

end InformationDensityLimits
