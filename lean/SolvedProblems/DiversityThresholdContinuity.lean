module

public import SolvedProblems.DiversityThresholdIntegral

@[expose] public section
noncomputable section
namespace PairConflictDiversity.Dissimilarity
open Finset Set Filter MeasureTheory
open scoped Topology
variable {I : Type*} [Fintype I]

/-- Entrywise convergence implies convergence of the threshold integral even if some point
types collide in the limit. Allow any countably generated filter of arrays. -/
theorem continuous_entries {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (D : Dissimilarity I)
    (A : ι → Dissimilarity I) (h : ∀ i j,Tendsto (fun n => (A n).dist i j) l (𝓝 (D.dist i j))) :
    Tendsto (fun n => (A n).diversity) l (𝓝 D.diversity) := by
  classical
  letI : NullSingletonClass scaleLaw := by unfold scaleLaw; infer_instance
  let b : ℝ := ∑ i,|D.weight i|
  have each (e f : I×I) : Tendsto (fun n => (A n).bottleneck e f) l (𝓝 (D.bottleneck e f)) :=
    ((h ..).max (h ..)).min ((h ..).max (h ..))
  have sums : Tendsto (fun n => ∑ i,|(A n).weight i|) l (𝓝 b) :=
    tendsto_finset_sum _ fun i _ => (h i.1 i.2).abs
  have gaps : Tendsto (fun n => ∑ i,|(A n).weight i-D.weight i|) l (𝓝 0) := by
    have g (i : I×I) : Tendsto (fun n => |(A n).weight i-D.weight i|) l (𝓝 0) := by
      simpa [weight] using ((h i.1 i.2).sub (tendsto_const_nhds (x:=D.weight i))).abs
    simpa using (tendsto_finset_sum Finset.univ (fun i _ => g i))
  let thresholds := Set.range (fun z : (I×I)×(I×I) => D.bottleneck z.1 z.2)
  have null : scaleLaw thresholds=0 := (Set.finite_range _).countable.measure_zero _
  have off : ∀ᵐ t ∂scaleLaw,t∉thresholds := by simpa [ae_iff] using null
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => b+1)
  · exact .of_forall fun n => (A n).measurable_integrand.aestronglyMeasurable
  · filter_upwards [sums.eventually_lt_const (show b<b+1 by linarith)] with n hn
    apply Eventually.of_forall
    intro t
    change ‖theta ((A n).conflict t) (A n).weight‖≤b+1
    rw [Real.norm_eq_abs,abs_of_nonneg (theta_nonneg ..)]
    exact (theta_bound _ _).trans hn.le
  · exact integrable_const _
  · filter_upwards [off] with t ht
    have stable (e f : I×I) : ∀ᶠ n in l, ((A n).bottleneck e f<t ↔ D.bottleneck e f<t) := by
      have ne : D.bottleneck e f≠t := fun eq => ht ⟨(e,f),eq⟩
      rcases lt_or_gt_of_ne ne with a|a
      · filter_upwards [(each e f).eventually_lt_const a] with n b; simp [a,b]
      · filter_upwards [(each e f).eventually_const_lt a] with n b; simp [not_lt.mpr a.le,not_lt.mpr b.le]
    have graphs : ∀ᶠ n in l, (A n).conflict t=D.conflict t := by
      have all : ∀ᶠ n in l,∀ e f, ((A n).bottleneck e f<t ↔ D.bottleneck e f<t) :=
        Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr (stable e)
      filter_upwards [all] with n h
      funext e f; exact propext (and_congr_right fun _ => h e f)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds gaps
    · exact .of_forall fun _ => dist_nonneg
    · filter_upwards [graphs] with n hn
      change Dist.dist (theta ((A n).conflict t) (A n).weight) (theta (D.conflict t) D.weight) ≤ _
      rw [Real.dist_eq,hn]
      exact theta_lipschitz ..
end PairConflictDiversity.Dissimilarity
