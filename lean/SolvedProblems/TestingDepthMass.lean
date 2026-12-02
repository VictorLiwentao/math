module

public import SolvedProblems.TestingDepthSupport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace TukeyTesting
open Set Filter MeasureTheory Topology
def mass (p : Bits) (u : Direction) (t : ℝ) := ∫ z in half u t,densityFactor p z ∂base

theorem mass_lower (p : Bits) (u : Direction) (t : ℝ) : normal.real (Ici t) ≤ mass p u t := by
  have h := integral_mono (μ:=base.restrict (half u t)) (integrable_const (1:ℝ)) (factor_integrable base p).restrict
    (fun z => (factor_bounds p z).1)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,base_half,mass] using h

theorem mass_exact {p : Bits} {u : Direction} (plain : ∀ z∈half u 0,densityFactor p z=1) :
    mass p u 0=1/2 := by
  unfold mass
  rw [setIntegral_congr_fun (measurable_half ..) (g:=fun _ => (1:ℝ)) (fun z hz => plain z hz),
    setIntegral_const,smul_eq_mul,mul_one,base_half,normal_half]

theorem mass_strict {p : Bits} {u : Direction} (capture : ∃ z,0<dot u z ∧ 1<densityFactor p z) :
    1/2<mass p u 0 := by
  let f (z : Plane) := densityFactor p z-1
  have hf : Integrable f base := (factor_integrable base p).sub (integrable_const 1)
  have hp : 0<∫ z in half u 0,f z ∂base := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun z => sub_nonneg.mpr (factor_bounds p z).1)) hf.restrict).2
    let U : Set Plane := {z | 0<dot u z ∧ 1<densityFactor p z}
    have ho : IsOpen U := (isOpen_lt continuous_const (show Continuous (dot u) by unfold dot; fun_prop)).inter
      (isOpen_lt continuous_const (factor_cont_z p))
    exact (ho.measure_pos base capture).trans_le (measure_mono (show U⊆Function.support f ∩ half u 0 from
      fun _ h => ⟨(sub_pos.mpr h.2).ne',h.1.le⟩))
  change 0 < ∫ z in half u 0,densityFactor p z-1 ∂base at hp
  rw [integral_sub (factor_integrable base p).restrict (integrable_const 1),setIntegral_const,smul_eq_mul,mul_one,base_half,normal_half] at hp
  exact sub_pos.mp hp

theorem unique_origin (p : Bits) :
    (∃! u : Direction,∀ v : Direction,mass p u 0≤mass p v 0) ↔ infinitelyActive p := by
  have minL := mass_exact (p:=p) (u:=left) (fun _ hz => left_factor p hz)
  have lower (v : Direction) : 1/2≤mass p v 0 := normal_half ▸ mass_lower p v 0
  constructor
  · intro only
    by_contra no
    obtain ⟨v,ne,plain⟩ := finite_second no
    apply ne
    exact only.unique (fun w => (mass_exact plain).le.trans (lower w)) (fun w => minL.le.trans (lower w))
  · intro yes
    refine ⟨left,fun v => minL.le.trans (lower v),?_⟩
    intro u hu
    by_contra ne
    exact ((mass_strict (infinite_capture yes ne)).trans_le (hu left)).ne minL.symm

theorem mass_cont (p : Bits) : Continuous (fun q : Direction × ℝ => mass p q.1 q.2) := by
  classical
  let F (q : Direction × ℝ) := (half q.1 q.2).indicator (densityFactor p)
  have rep (q : Direction × ℝ) : mass p q.1 q.2=∫ z,F q z ∂base := (integral_indicator (measurable_half ..)).symm
  simp_rw [rep]
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto (fun v => ∫ z,F v z ∂base) (𝓝 q) (𝓝 (∫ z,F q z ∂base))
  refine tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=F q) (μ:=base) (fun _ => (4:ℝ))
    (.of_forall (fun v => ((factor_cont_z p).aestronglyMeasurable.indicator (measurable_half v.1 v.2)))) ?_ (integrable_const _) ?_
  · apply Filter.Eventually.of_forall; intro v
    apply ae_of_all; intro z
    apply (norm_indicator_le_norm_self ..).trans
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_bounds p z).1)]
    exact (factor_bounds ..).2
  · have non : ∀ᵐ z ∂base,dot q.1 z≠q.2 := by
      rw [ae_iff]; simpa using half_null_boundary q.1 q.2
    filter_upwards [non] with z hz
    have dotcont : Continuous (fun v : Direction × ℝ => dot v.1 z) := by unfold dot; fun_prop
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with low|high
    · have ev := (isOpen_lt dotcont continuous_snd).mem_nhds low
      filter_upwards [ev] with v hv
      have a : z∉half q.1 q.2 := not_le_of_gt low
      have b : z∉half v.1 v.2 := not_le_of_gt hv
      simp [F,indicator_of_notMem,a,b]
    · have ev := (isOpen_lt continuous_snd dotcont).mem_nhds high
      filter_upwards [ev] with v hv
      have a : z∈half q.1 q.2 := high.le
      have b : z∈half v.1 v.2 := le_of_lt hv
      simp [F,indicator_of_mem,a,b]

instance : CompactSpace Direction := by
  have closed : IsClosed {u : Plane | u.1^2+u.2^2=1} := isClosed_eq (by fun_prop) continuous_const
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed
  intro u h
  exact ⟨abs_le.mp (coordinates ⟨u,h⟩).1,abs_le.mp (coordinates ⟨u,h⟩).2⟩

/-- There is a single point with strictly higher depth than the origin. -/
theorem off_median (p : Bits) :
    ∃ x : Plane,∃ r : ℝ,1/2<r ∧ ∀ u : Direction,r≤mass p u (dot u x) := by
  classical
  let t (n : ℕ) := scale n
  have tend : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (n) : 0<t n := scale_pos n
  have con (n : ℕ) : Continuous fun u : Direction => mass p u (dot u (t n,0)) := by
    apply (mass_cont p).comp (f:=fun u : Direction => (u,dot u (t n,0)))
    unfold dot; fun_prop
  have minimum (n : ℕ) := isCompact_univ.exists_isMinOn (show (univ : Set Direction).Nonempty from ⟨left,mem_univ _⟩) (con n).continuousOn
  by_contra! no
  choose v _ hv using minimum
  have small (n) : mass p (v n) (dot (v n) (t n,0))≤1/2 := by
    by_contra! hi
    obtain ⟨u,hu⟩ := no (t n,0) _ hi
    exact (hv n (mem_univ u)).not_gt hu
  obtain ⟨u,φ,inc,lim⟩ := CompactSpace.tendsto_subseq v
  have cv : Tendsto (fun n => dot (v (φ n)) (t (φ n),0)) atTop (𝓝 0) := by
    have a : Continuous (fun u : Direction => u.val.1) := by fun_prop
    simpa [dot] using (a.continuousAt.tendsto.comp lim).mul (tend.comp inc.tendsto_atTop)
  have mlim := (mass_cont p).continuousAt.tendsto.comp (lim.prodMk_nhds cv)
  have le : mass p u 0≤1/2 := le_of_tendsto_of_tendsto' mlim tendsto_const_nhds (fun n => small (φ n))
  have neg : u.val.1<0 := lt_of_not_ge (fun h => (mass_strict (right_capture p u h)).not_ge le)
  have eventuallyNeg := ((show Continuous fun u : Direction => u.val.1 by fun_prop).continuousAt.tendsto.comp lim).eventually (eventually_lt_nhds neg)
  obtain ⟨n,hn⟩ := eventuallyNeg.exists
  have strict : dot (v (φ n)) (t (φ n),0)<0 := by simpa [dot] using mul_neg_of_neg_of_pos hn (pos (φ n))
  exact ((normal_tail_strict strict).trans_le (mass_lower ..)).not_ge (small (φ n))

end TukeyTesting
