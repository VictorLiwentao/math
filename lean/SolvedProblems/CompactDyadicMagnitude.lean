module

public import SolvedProblems.CompactDyadicCompact
public import SolvedProblems.CompactDyadicBounds

/-!
# The quantitative one-point gap

We use two copies of a tail of the Bernoulli example with parameter `c/2`,
glued at the zero indicator. This gives the two explicit bounds of Theorem B
with a different dyadic family from the paper's finite marker levels.
-/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Real Filter Topology Asymptotics

theorem expansion {c : ℝ} (hc : 0≤c) {m : ℝ → ℝ}
    (h : ∀ t>0, low c t ≤ m t ∧ m t ≤ high c t) :
    Tendsto m (𝓝[>] 0) (𝓝 (1+c^2/4)) ∧
    (fun t => m t - (1+c^2/4+(1+c/2)*t)) =O[𝓝[>] (0:ℝ)] (fun t => t^2) := by
  constructor
  · have A : Continuous (low c) := by unfold low; fun_prop
    have B : Continuous (high c) := by unfold high; fun_prop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=low c) (h:=high c)
    · simpa [low] using (A.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    · simpa [high] using (B.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).2
  · apply IsBigO.of_bound (exp 1+c*(2+c)^2*exp (2*(2+c)))
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    change 0<t at ht
    obtain ⟨A,B⟩ := h t ht
    unfold low at A
    unfold high at B
    have P : 0≤m t-(1+c^2/4+(1+c/2)*t) := by nlinarith only [A,sq_nonneg t]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg P,abs_of_nonneg (sq_nonneg t)]
    have H := (exp_tail ht.le 2).2
    norm_num [Finset.sum_range_succ] at H
    have D := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht'.le) (sq_nonneg t)
    have E : exp (2*(2+c)*t) ≤ exp (2*(2+c)) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) ht'.le)
    have F : t^3 ≤ t^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ht'.le
    have G := mul_le_mul_of_nonneg_left (mul_le_mul E F (by positivity) (exp_pos _).le)
      (show 0≤c*(2+c)^2 by positivity)
    nlinarith only [B,H,D,G]

/-- Theorem B with the signed-energy definition of magnitude. -/
theorem quantitative_gap (c : ℝ) (hc : 0<c) :
    ∃ K : Set IntervalL1, K.Countable ∧ IsCompact K ∧
      (∀ x, AccPt x (𝓟 K) ↔ x=0) ∧
      (∀ t>0, BddAbove (ratios K dist t)) ∧
      (∀ x r, IsCompact (K ∩ Metric.closedBall x r) ∧
        ∀ t>0, BddAbove (ratios (K ∩ Metric.closedBall x r) dist t)) ∧
      (∀ F : Finset IntervalL1, (↑F:Set _)⊆K → F.Nonempty →
        Tendsto (magnitude (↑F : Set IntervalL1)) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ t>0, 1+t+(t+c)^2/4 ≤ magnitude K t ∧
        magnitude K t ≤ exp t+c*t/2+c^2/4+c*(2+c)^2*exp (2*(2+c)*t)*t^3) ∧
      Tendsto (magnitude K) (𝓝[>] 0) (𝓝 (1+c^2/4)) ∧
      (fun t => magnitude K t - (1+c^2/4+(1+c/2)*t)) =O[𝓝[>] (0:ℝ)] (fun t => t^2) := by
  have hc' : 0<c/2 := by positivity
  obtain ⟨N,hN⟩ := exists_tail hc'
  obtain ⟨f,hz,hd⟩ := placement hc'.le
  let K := space f N
  have eq (t : ℝ) : ratios K dist t = ratios (both (keep N)) (distance (c/2)) t := by
    rw [show K = f '' both (keep N) from rfl,image_ratios]
    simp_rw [hd]
  have bdd (t : ℝ) (ht : 0<t) : BddAbove (ratios K dist t) := by
    rw [eq]; exact ⟨_,upper_ratios hc.le ht.le hN⟩
  have bounds (t : ℝ) (ht : 0<t) : low c t ≤ magnitude K t ∧ magnitude K t ≤ high c t := by
    rw [magnitude,eq]
    exact ⟨lower_ratios hc.le ht hN,csSup_le ⟨0,Or.inl rfl⟩ (upper_ratios hc.le ht.le hN)⟩
  have hK := compact hz hd N
  refine ⟨K,(Set.countable_range f).mono (Set.image_subset_range _ _),hK,
    accum hz hd hc'.le N,bdd,?_,?_,bounds,expansion hc.le bounds⟩
  · intro x r
    exact ⟨hK.inter_right Metric.isClosed_closedBall, fun t ht =>
      (bdd t ht).mono (ratios_mono Set.inter_subset_left dist t)⟩
  · intro F hF
    exact finite_sample hc'.le f hd F (hF.trans (Set.image_subset_range _ _))

end OnePointGap.Dyadic
