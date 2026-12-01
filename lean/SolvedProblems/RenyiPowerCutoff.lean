module

public import SolvedProblems.RenyiCriticalCaps
public import SolvedProblems.RenyiCutoffContinuity
public import SolvedProblems.RenyiFiniteComparison

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Filter
open scoped Topology

theorem normalized_prescribed {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    {g ε c l R p d : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (hp : 0<p)
    (Z : 0<moment ν (powerTilt l g ε c R) 1) (value : divergence p ν (normalized ν (powerTilt l g ε c R))=d) :
    Prescribed ν p d (normalized ν (powerTilt l g ε c R)) ∧
      ∀q : ℝ,0≤q → Integrable (fun x=>(normalized ν (powerTilt l g ε c R) x)^q) ν := by
  let h:=@powerTilt n l g ε c R
  let z:=moment ν h 1
  have hi:=powerTilt_stats (ν:=ν) l c R hg ep e1
  have nn : ∀x,0≤h x:=powerTilt_nn l g ep c R
  have mz : Measurable (normalized ν h):=(powerTilt_meas n l g ε c R).div_const _
  have pow (q : ℝ) (hq : 0≤q) : Integrable (fun x=>(normalized ν h x)^q) ν := by
    have split (x : Space n) : (normalized ν h x)^q=(h x)^q/z^q:=Real.div_rpow (nn x) Z.le q
    simp_rw [split];exact (hi.2.2 _ hq).div_const _
  have logint : Integrable (fun x=>normalized ν h x*log (normalized ν h x)) ν := by
    apply ((integrable_const (1:ℝ) (μ:=ν)).add ((pow 2 (by norm_num)).div_const (2-1))).mono' (mz.mul mz.log).aestronglyMeasurable
    exact .of_forall fun x=>mul_log_bound (div_nonneg (nn x) Z.le) (by norm_num : (1:ℝ)<2)
  refine ⟨⟨mz,fun x=>div_nonneg (nn x) Z.le,hi.1.div_const _,?_,fun _=>pow _ hp.le,fun _=>logint,value⟩,pow⟩
  unfold normalized;rw [integral_div];simpa [moment] using div_self Z.ne'

/-- At and above the cutoff, the high divergence is unbounded even among bounded,
compactly supported examples with exactly the prescribed low divergence. -/
theorem critical_and_supercritical (n : ℕ) {a b s p q d : ℝ} (hb : 0<b) (hk : 0<exponent n a b)
    (hs : 0<s) (hp : 0<p) (pq : p<q) (hq : 1<q) (hd : 0<d) (critical : s*exponent n a b≤q) (L : ℝ) :
    ∃u : Space n→ℝ, Prescribed (reference n a b) p d u ∧ PowerConcave s u ∧
      HasCompactSupport u ∧ Integrable (fun x=>(u x)^q) (reference n a b) ∧ L<divergence q (reference n a b) u := by
  have ha : 0<a:=by unfold exponent at hk;by_contra! h;have:=mul_nonpos_of_nonpos_of_nonneg h hb.le;linarith [Nat.cast_nonneg (α:=ℝ) n]
  let ν:=reference n a b
  letI : IsProbabilityMeasure ν:=reference_probability n ha hb hk
  let g:=exponent n a b/q
  have qp:=hp.trans pq
  have gp : 0<g:=div_pos hk qp
  have eq : g*q=exponent n a b:=div_mul_cancel₀ _ qp.ne'
  have gs : g*s≤1 := by dsimp [g];rw [div_mul_eq_mul_div,div_le_one qp];simpa [mul_comm] using critical
  have low : g<exponent n a b := by nlinarith [mul_pos gp (sub_pos.mpr hq)]
  have lowp : p*g<exponent n a b := by nlinarith [mul_pos gp (sub_pos.mpr pq)]
  obtain ⟨l,r,lr,lz,rz,ld,rd⟩:=bracket ν (slice_ae n a b) hd
  let T:=(2:ℝ)^q*exp ((q-1)*L)
  choose R grows high using fun j : ℕ=>high_power_cap n ha hb hk (slope_pos j) (slope_le j) gp qp eq l r (j:ℝ) T
  have big : Tendsto R atTop atTop:=tendsto_atTop_mono grows tendsto_natCast_atTop_atTop
  let h (j : ℕ) (c : ℝ):=@powerTilt n l g (slope j) c (R j)
  have dl:=power_divergence_limit n ha hb gp hp low lowp l l big lz
  have dr:=power_divergence_limit n ha hb gp hp low lowp l r big rz
  have zl:=small_order_limit ha hb gp one_pos (by simpa using low) l l big
  have zr:=small_order_limit ha hb gp one_pos (by simpa using low) l r big
  have pr:=small_order_limit ha hb gp hp (by simpa [mul_comm] using lowp) l r big
  have m2 : mass ν l<2:=by
    have b:=measureReal_mono (μ:=ν) (subset_univ {x | l≤coord x})
    rw [probReal_univ] at b;exact b.trans_lt (by norm_num)
  obtain ⟨j,J⟩:=((dl.eventually (gt_mem_nhds ld)).and ((dr.eventually (lt_mem_nhds rd)).and
    ((zr.eventually (lt_mem_nhds rz)).and ((zl.eventually (gt_mem_nhds m2)).and (pr.eventually (lt_mem_nhds rz)))))).exists
  obtain ⟨dl',dr',zr',zl',pr'⟩:=J
  have con:=power_cutoff_continuous (ν:=ν) (slice_ae n a b) gp.le (slope_pos j).le (slope_le j) hp l (R j) l r zr' pr'
  obtain ⟨c,hc,val⟩:=intermediate_value_Icc lr con (show d∈_ from ⟨dl'.le,dr'.le⟩)
  have ant (t : ℝ) (ht : 0<t) : Antitone (fun v=>moment ν (h j v) t):=power_antitone gp.le (slope_pos j).le (slope_le j) ht l (R j)
  let z:=moment ν (h j c) 1
  have z0 : 0<z:=zr'.trans_le (ant 1 one_pos hc.2)
  have z2 : z≤2:=(ant 1 one_pos hc.1).trans zl'.le
  obtain ⟨H,int⟩:=normalized_prescribed (ν:=ν) gp.le (slope_pos j).le (slope_le j) hp z0 val
  refine ⟨normalized ν (h j c),H,normalized_shape ν l c (R j) (slope_pos j).le (mul_nonneg gp.le hs.le) gs hc.1 z0,?_,int q qp.le,?_⟩
  · apply HasCompactSupport.intro (K:=Metric.closedBall 0 (R j)) (isCompact_closedBall _ _)
    intro x hx
    have out : x∉powerCap c (R j):=fun a=>hx (by simpa using a.1)
    simp [h,normalized,powerTilt,out]
  · rw [divergence,if_neg hq.ne',relative_power_formula ν (h j c) (powerTilt_nn l g (slope_pos j).le c (R j)) z0]
    have hT : T<moment ν (h j c) q:=(high j).trans_le (ant q qp hc.2)
    have tp : 0<T:=by dsimp [T];positivity
    have zq:=Real.rpow_pos_of_pos z0 q
    apply (lt_div_iff₀ (sub_pos.mpr hq)).mpr
    apply (Real.lt_log_iff_exp_lt (div_pos (tp.trans hT) zq)).mpr
    apply (lt_div_iff₀ zq).mpr
    apply lt_of_le_of_lt _ hT
    dsimp [T];rw [mul_comm L (q-1),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow z0.le z2 qp.le) (exp_pos _).le

/-- The exact finite-comparison cutoff for positive power concavity on the
generalized Gaussian power-law reference in every positive dimension. -/
theorem sharp_power_order_cutoff (n : ℕ) {a b s p q d : ℝ} (hb : 0<b) (hk : 0<exponent n a b)
    (hs : 0<s) (hp : 0<p) (pq : p<q) (hq : 1<q) (hd : 0<d) :
    FinitePowerComparison (reference n a b) s p q d ↔ q<s*exponent n a b := by
  constructor
  · rintro ⟨K,H⟩;by_contra! bad
    obtain ⟨u,U,F,_,_,large⟩:=critical_and_supercritical n hb hk hs hp pq hq hd bad K
    exact (not_lt.mpr (H u U F).2) large
  · intro sub
    have ha : 0<a:=by unfold exponent at hk;by_contra! h;have:=mul_nonpos_of_nonpos_of_nonneg h hb.le;linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact subcritical_comparison ha hb hk hp hq hs sub

end PowerTail
