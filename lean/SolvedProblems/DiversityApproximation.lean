module

public import SolvedProblems.DiversityFiniteGrid
public import SolvedProblems.DiversityStrictUniqueness
public import SolvedProblems.DiversityThresholdContinuity

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Set Finset MeasureTheory
open scoped InnerProductSpace
variable {I : Type*} [Fintype I]

theorem single_weight {R : I→I→Prop} (irr : ∀ i,¬R i i) (w : I→ℝ) (j : I) : w j≤theta R w := by
  classical
  let u : E 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.single]
  let v (i : I) := if i=j then u else 0
  let W : Witness R := ⟨1,u,v,hu,fun i => by
    by_cases h : i=j
    · simp [v,h,real_inner_self_eq_norm_sq]
    · simp [v,h],fun i k e => by
    by_cases a : i=j <;> by_cases b : k=j
    · subst i; subst k; exact (irr _ e).elim
    all_goals simp [v,a,b]⟩
  apply le_trans _ (le_theta W w)
  change w j≤∑ i,w i*‖v i‖^2
  rw [sum_eq_single j (fun k _ ne => by simp [v,ne]) (by simp)]
  simp [v,hu]

namespace Dissimilarity
variable [DecidableEq I]
theorem entry_le_diversity (D : Dissimilarity I) (i j : I) : D.dist i j≤D.diversity := by
  have h := integral_mono (μ:=scaleLaw) (integrable_const (D.dist i j)) D.integrable_integrand
    (fun t => single_weight (R:=D.conflict t) (fun k h => h.1 rfl) D.weight (i,j))
  simpa only [integral_const,probReal_univ,one_smul,diversity] using h

theorem widths_sum (D : Dissimilarity I) : ∑ s∈D.cuts,(s-D.previous s)=1 := by
  classical
  let F (s : ℝ) := (D.cell s).indicator (fun _ => (1:ℝ))
  have eq : (fun _ : ℝ => (1:ℝ)) =ᵐ[scaleLaw] fun t => ∑ s∈D.cuts,F s t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    obtain ⟨s,hs,m⟩ := D.cell_cover ht
    rw [sum_eq_single s (fun b hb ne => indicator_of_notMem (fun h => ne (D.cell_unique hb hs h m)) _)
      (by simp [hs])]
    exact (indicator_of_mem m (fun _ => (1:ℝ))).symm
  have h := integral_congr_ae eq
  have hi (s : ℝ) (_ : s∈D.cuts) : Integrable (F s) scaleLaw := (integrable_const _).indicator measurableSet_Ioc
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum D.cuts hi] at h
  apply Eq.trans _ h.symm
  apply sum_congr rfl
  intro s hs
  have sub : D.cell s⊆Set.Ioc 0 1 := Set.Ioc_subset_Ioc (D.previous_nonneg _) (D.cuts_range hs).2
  change _ = ∫ t,(D.cell s).indicator (fun _ => (1:ℝ)) t ∂scaleLaw
  have meas : MeasurableSet (D.cell s) := measurableSet_Ioc
  rw [integral_indicator_const _ meas,smul_eq_mul,mul_one,measureReal_def,scaleLaw,
    Measure.restrict_apply meas,Set.inter_eq_left.mpr sub]
  change _ = (volume (Set.Ioc (D.previous s) s)).toReal
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (D.previous_lt hs).le)]

theorem relative_error (D : Dissimilarity I) {ε : ℝ} (he : 0≤ε) (i j : I) (estimate : ℝ→ℝ)
    (precision : ∀ s∈D.cuts,|estimate s-D.integrand (D.midpoint s)|≤ε*D.dist i j) :
    |(∑ s∈D.cuts,(s-D.previous s)*estimate s)-D.diversity|≤ε*D.diversity := by
  nth_rw 1 [D.quadrature]
  rw [←sum_sub_distrib]
  have bound (s : ℝ) (hs : s∈D.cuts) :
      |(s-D.previous s)*estimate s-(s-D.previous s)*D.integrand (D.midpoint s)| ≤ (s-D.previous s)*(ε*D.dist i j) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (D.previous_lt hs).le)]
    exact mul_le_mul_of_nonneg_left (precision s hs) (sub_nonneg.mpr (D.previous_lt hs).le)
  calc _ ≤ ∑ s∈D.cuts, |(s-D.previous s)*estimate s-(s-D.previous s)*D.integrand (D.midpoint s)| :=
         abs_sum_le_sum_abs _ _
       _ ≤ _ := sum_le_sum bound
       _ = ε*D.dist i j := by rw [←sum_mul,D.widths_sum,one_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left (D.entry_le_diversity i j) he

theorem rational_grid (D : Dissimilarity I) (rat : ∀ i j,∃ q : ℚ,(q:ℝ)=D.dist i j) {s : ℝ} (hs : s∈D.cuts) :
    (∃ q : ℚ,(q:ℝ)=s) ∧ (∃ q : ℚ,(q:ℝ)=D.midpoint s) ∧ ∃ q : ℚ,(q:ℝ)=s-D.previous s := by
  have cut {x : ℝ} (hx : x∈D.cuts) : ∃ q : ℚ,(q:ℝ)=x := by
    rcases mem_insert.mp hx with eq|mem
    · exact ⟨1,by simp [eq]⟩
    · obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp mem).1
      rw [←hj]; exact rat _ _
  obtain ⟨s',rfl⟩ := cut hs
  have prior : ∃ q : ℚ,(q:ℝ)=D.previous s' := by
    have mem : D.previous s'∈D.earlier s' := max'_mem ..
    rcases mem_insert.mp mem with h|h
    · exact ⟨0,by simp [h]⟩
    · exact cut (mem_filter.mp h).1
  obtain ⟨p,hp⟩ := prior
  refine ⟨⟨s',rfl⟩,⟨(p+s')/2,?_⟩,⟨s'-p,?_⟩⟩ <;> simp [midpoint,←hp]

end Dissimilarity
end PairConflictDiversity
