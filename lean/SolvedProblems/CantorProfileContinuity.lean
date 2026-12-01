module

public import SolvedProblems.CantorProfileBlocks
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section
namespace CantorProfile
open Filter Set Topology

/-- The finitely many codes below a given integer can involve only bounded word lengths. -/
def prefixBound (n : ℕ) : ℕ :=
  ∑ j∈Finset.range n, ((Encodable.decode (α:=List Bool) j).getD []).length

theorem length_le_of_code_lt {s : Branch} {k n : ℕ} (h : code s k<n) : k≤prefixBound n := by
  have H := Finset.single_le_sum (s:=Finset.range n)
    (f:=fun j=>((Encodable.decode (α:=List Bool) j).getD []).length)
    (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr h)
  simpa [prefixBound,code,word] using H

theorem prefix_code_eq {s t : Branch} {k N : ℕ} (h : ∀ i<N,s i=t i) (hk : k≤N) :
    code s k=code t k := by
  unfold code word
  congr 2
  funext i
  exact h i (i.isLt.trans_le hk)

theorem prefix_active_eq {s t : Branch} {n N : ℕ} (hn : n≤N)
    (h : ∀ i<prefixBound N,s i=t i) : active (positions s) n=active (positions t) n := by
  classical
  have inc {v w : Branch} (hp : ∀ i<prefixBound N,v i=w i) (j : ℕ)
      (hj : j<n) (hv : j∈positions v) : j∈positions w := by
    obtain ⟨k,lo,hi⟩:=hv
    have below : code v k<N := ((boundary_ge _).trans lo).trans_lt (hj.trans_le hn)
    have eq := prefix_code_eq hp (length_le_of_code_lt below)
    exact ⟨k,eq ▸ lo,eq ▸ hi⟩
  ext j
  simp only [active,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun ⟨hj,hv⟩=>⟨hj,inc h j hj hv⟩,fun ⟨hj,hw⟩=>⟨hj,inc (fun i hi=>(h i hi).symm) j hj hw⟩⟩

theorem prefix_nhds (s : Branch) (N : ℕ) : ∀ᶠ t in 𝓝 s, ∀ k<N,s k=t k := by
  induction N with
  | zero => simp
  | succ n ih =>
    have step : ∀ᶠ t in 𝓝 s,t n=s n :=
      ((continuous_apply n).continuousAt : ContinuousAt (fun t : Branch=>t n) s) (IsOpen.mem_nhds (isOpen_discrete ({s n}:Set Bool)) (mem_singleton _))
    filter_upwards [ih,step] with t ht hN
    intro k hk;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with z|rfl
    · exact ht _ z
    · exact hN.symm

theorem local_weights (s : Branch) (N : ℕ) :
    ∀ᶠ t in 𝓝 s, ∀ n≤N,weight (positions s) n=weight (positions t) n := by
  filter_upwards [prefix_nhds s (prefixBound N)] with t ht
  intro n hn
  simp only [weight,count,prefix_active_eq hn ht]

theorem cost_geometric (P : Set ℕ) (n : ℕ) {r : ℝ} (hr : 0≤r) :
    (3/2:ℝ)^n*r ≤ costLine P n r := by
  classical
  have card : count P n≤n := by simpa [count,active] using Finset.card_filter_le (Finset.range n) (·∈P)
  have step : (2⁻¹:ℝ)^n≤weight P n := pow_le_pow_of_le_one (by norm_num) (by norm_num) card
  rw [costLine,max_eq_right hr]
  calc
    _ = (2⁻¹:ℝ)^n*(3^n*r) := by rw [show (3/2:ℝ)=2⁻¹*3 by norm_num,mul_pow];ring
    _ ≤ weight P n*(3^n*r) := mul_le_mul_of_nonneg_right step (by positivity)
    _ ≤ _ := by linarith [weight_pos P n]

theorem cost_zero_level (P : Set ℕ) (r : ℝ) : costLine P 0 r=1+max 0 r := by
  simp [costLine,weight,count,active]

theorem joint_gauge_continuous :
    Continuous (fun p : Branch×ℝ=>gauge (positions p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,r⟩
  rcases le_or_gt r 0 with hr|hr
  · have hzero : gauge (positions s) r=0 := le_antisymm ((gauge_mono _ hr).trans_eq (gauge_zero (positions_infinite s))) (gauge_nonneg ..)
    change Tendsto _ _ (𝓝 (gauge (positions s) r));rw [hzero]
    apply tendsto_order.mpr
    refine ⟨fun a ha=>Eventually.of_forall (fun _=>ha.trans_le (gauge_nonneg ..)),?_⟩
    intro b hb
    obtain ⟨n,hn⟩:=((weight_limit (positions_infinite s)).eventually_lt_const hb).exists
    have hline : Continuous (fun p : Branch×ℝ=>costLine (positions s) n p.2) := by unfold costLine;fun_prop
    have near := hline.continuousAt.eventually_lt continuousAt_const (x₀:= (s,r)) (show costLine (positions s) n r<b by simpa [costLine,max_eq_left hr] using hn)
    filter_upwards [near,continuous_fst.continuousAt (local_weights s n)] with p hp h
    apply (gauge_le _ n _).trans_lt
    simpa only [costLine,←h n le_rfl] using hp
  · have grow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2)).atTop_mul_const (show 0<r/2 by linarith)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (grow.eventually_ge_atTop (1+2*r))
    have near : (fun p : Branch×ℝ=>gauge (positions p.1) p.2) =ᶠ[𝓝 (s,r)] fun p=>gauge (positions s) p.2 := by
      have dn : ∀ᶠ p : Branch×ℝ in 𝓝 (s,r),r/2<p.2 := continuous_snd.continuousAt (lt_mem_nhds (show r/2<r by linarith))
      have up : ∀ᶠ p : Branch×ℝ in 𝓝 (s,r),p.2<2*r := continuous_snd.continuousAt (gt_mem_nhds (show r<2*r by linarith))
      filter_upwards [dn,up,continuous_fst.continuousAt (local_weights s N)] with p lo hi eq
      have cmp {v w : Branch} (same : ∀ n≤N,weight (positions v) n=weight (positions w) n) :
          gauge (positions v) p.2≤gauge (positions w) p.2 := by
        apply le_ciInf;intro n
        by_cases early:n≤N
        · simpa only [costLine,←same n early] using gauge_le (positions v) n p.2
        · calc
            _ ≤ costLine (positions v) 0 p.2 := gauge_le _ _ _
            _ ≤ 1+2*r := by rw [cost_zero_level,max_eq_right (by linarith)];linarith
            _ ≤ (3/2:ℝ)^n*(r/2) := hN n (by omega)
            _ ≤ (3/2:ℝ)^n*p.2 := by gcongr
            _ ≤ _ := cost_geometric _ _ (by linarith)
      exact le_antisymm (cmp (fun n hn=>(eq n hn).symm)) (cmp eq)
    exact ((gauge_continuous (positions_infinite s)).comp continuous_snd).continuousAt.congr_of_eventuallyEq near

def intervalGauge (s : Branch) : C(Set.Icc (0:ℝ) 1,ℝ) :=
  ⟨fun r=>gauge (positions s) r, (gauge_continuous (positions_infinite s)).comp continuous_subtype_val⟩

/-- The interval gauges depend continuously on the Cantor parameter in the uniform norm. -/
theorem intervalGauge_continuous : Continuous intervalGauge := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Branch×Set.Icc (0:ℝ) 1=>gauge (positions p.1) (p.2:ℝ))
  have hc : Continuous (fun p : Branch×Set.Icc (0:ℝ) 1=>(p.1,(p.2:ℝ))) := by fun_prop
  exact Continuous.comp (f:=fun p : Branch×Set.Icc (0:ℝ) 1=>(p.1,(p.2:ℝ))) (g:=fun p : Branch×ℝ=>gauge (positions p.1) p.2) joint_gauge_continuous hc

theorem gauges_uniformly_close (s : Branch) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t in 𝓝 s,∀ r∈Set.Icc (0:ℝ) 1, |gauge (positions t) r-gauge (positions s) r|<ε := by
  have h := intervalGauge_continuous.continuousAt (Metric.ball_mem_nhds (intervalGauge s) hε)
  filter_upwards [h] with t ht
  intro r hr
  exact (ContinuousMap.dist_apply_le_dist (f:=intervalGauge t) (g:=intervalGauge s) ⟨r,hr⟩).trans_lt ht
end CantorProfile
