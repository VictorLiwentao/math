module

public import SolvedProblems.CompactDyadicInterval

/-! The infinite union is compact and its only accumulation point is zero. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Real Filter Topology

def space (f : Label → IntervalL1) (N : ℕ) := f '' both (keep N)

theorem at_level {i : Sites} {N : ℕ} : some i ∈ keep N ↔ N ≤ i.1 := by
  simp [keep]

theorem keep_zero (N : ℕ) : none ∈ keep N := by simp [keep]

theorem levels : Tendsto (fun i : Bool × Sites => i.2.1) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro n
  rw [Filter.eventually_cofinite]
  exact (Set.finite_univ.prod
    (Filter.eventually_cofinite.mp (tendsto_atTop.mp cofinite_levels n))).subset
    (fun _ hi => ⟨Set.mem_univ _,hi⟩)

def seq (f : Label → IntervalL1) (N : ℕ) (i : Bool × Sites) : IntervalL1 :=
  if N ≤ i.2.1 then f (i.1,some i.2) else 0

variable {c : ℝ} {f : Label → IntervalL1}
    (hz : ∀ x, f (x,none) = 0)
    (hd : ∀ i j, dist (f i) (f j) = distance c i j)

include hz in
theorem union_range (N : ℕ) : space f N = insert 0 (Set.range (seq f N)) := by
  ext x
  constructor
  · rintro ⟨⟨b,i⟩,hi,rfl⟩
    cases i with
    | none => exact Or.inl (hz b)
    | some i =>
      have h : N ≤ i.1 := at_level.mp hi
      exact Or.inr ⟨(b,i),by simp [seq,h]⟩
  · rintro (rfl|⟨⟨b,i⟩,rfl⟩)
    · exact ⟨(true,none),keep_zero N,hz true⟩
    · by_cases h : N ≤ i.1
      · exact ⟨(b,some i),at_level.mpr h,by simp [seq,h]⟩
      · exact ⟨(b,none),keep_zero N,by simp [seq,h,hz]⟩

include hz hd in
theorem seq_zero (N : ℕ) : Tendsto (seq f N) cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : ContinuousAt (rad c) 0 := by unfold rad; fun_prop
  have T := h.tendsto.comp (prob_limit.comp levels)
  rw [show rad c 0=0 by simp [rad]] at T
  apply T.congr'
  filter_upwards [tendsto_atTop.mp levels N] with i hi
  rw [seq,ite_eq_left hi,← dist_zero_right,← hz i.1,hd]
  simp [Function.comp_def,distance,scaledDist,p,rad]

include hz hd in
theorem compact (N : ℕ) : IsCompact (space f N) := by
  rw [union_range hz]
  exact (seq_zero hz hd N).isCompact_insert_range_of_cofinite

include hd in
theorem apart (hc : 0≤c) (b : Bool) (i : Sites) {j : Label} (h : (b,some i)≠j) :
    prob i.1 ≤ dist (f (b,some i)) (f j) := by
  rcases j with ⟨a,j⟩
  rw [hd,distance]
  by_cases eq : b=a
  · subst a
    have ne : some i ≠ j := by intro e; exact h (by rw [e])
    simpa only [ite_true,site_dist] using
      (show prob i.1 ≤ scaledDist c (some i) j from by
        rw [← site_dist hc]; exact separated hc ne)
  · simp only [ite_eq_right eq]
    change prob i.1 ≤ rad c (prob i.1) + rad c (p j)
    unfold rad
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
      (le_add_of_nonneg_right (by positivity [(p_bounds j).1]))

include hz hd in
theorem accum (hc : 0≤c) (N : ℕ) (x : IntervalL1) :
    AccPt x (𝓟 (space f N)) ↔ x=0 := by
  constructor
  · intro hx
    have mem : x ∈ space f N := (compact hz hd N).isClosed.closure_subset
      (mem_closure_iff_clusterPt.mpr hx.clusterPt)
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem
    cases i with
    | none => exact hz b
    | some i =>
      obtain ⟨y,⟨yb,j,_,hy⟩,ne⟩ := accPt_iff_nhds.mp hx
        (Metric.ball _ (prob i.1)) (Metric.ball_mem_nhds _ (prob_pos _))
      subst y
      have H : (b,some i)≠j := fun eq => ne (congrArg f eq.symm)
      rw [Metric.mem_ball,dist_comm] at yb
      exact (not_lt_of_ge (apart hd hc b i H) yb).elim
  · rintro rfl
    apply accPt_iff_nhds.mpr
    intro U hU
    let a (n : ℕ) : Sites := ⟨n, ⟨0,pow_pos (width_pos n) 4⟩⟩
    have inj : Function.Injective (fun n => (true,a n)) := fun _ _ e =>
      congrArg (fun i : Bool × Sites => i.2.1) e
    have T := (seq_zero hz hd N).comp inj.tendsto_cofinite
    have ev := T.eventually hU
    rw [Nat.cofinite_eq_atTop] at ev
    obtain ⟨n,hn,hn'⟩ := (ev.and (eventually_ge_atTop N)).exists
    change seq f N (true,a n) ∈ U at hn
    rw [seq,ite_eq_left (show N ≤ (a n).1 from hn')] at hn
    refine ⟨f (true,some (a n)),⟨hn,⟨(true,some (a n)),at_level.mpr hn',rfl⟩⟩,?_⟩
    intro e
    have sep := apart hd hc true (a n) (j:=(true,none)) (by simp)
    rw [e,hz,dist_self] at sep
    exact (prob_pos _).not_ge sep

end OnePointGap.Dyadic
