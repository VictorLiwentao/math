module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Logic.Equiv.Finset

@[expose] public section
noncomputable section
namespace SurfaceComparison
open Real Filter Set Metric
open scoped Topology OnePoint
abbrev E := ℂ
abbrev Index := OnePoint ℕ
abbrev Pair := (Index × Index) × Bool
abbrev Label := (ℕ × ℕ) × Bool
def coordinate (i : Index) : ℝ := i.elim 0 (fun n=>((n:ℝ)+1)⁻¹)
theorem coordinate_cont : Continuous coordinate := by
  apply (OnePoint.continuous_iff_from_nat _).mpr
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
theorem coordinate_inj : Function.Injective coordinate := by
  intro a b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · simp
  · rename_i b; change (0:ℝ)=((b:ℝ)+1)⁻¹ → _; simp; positivity
  · rename_i a; change ((a:ℝ)+1)⁻¹=(0:ℝ) → _; simp; positivity
  · rename_i a b
    intro h; change ((a:ℝ)+1)⁻¹=((b:ℝ)+1)⁻¹ at h
    have : a=b := by exact_mod_cast (add_right_cancel (inv_injective h))
    rw [this]
def coordRat (i : Index) : ℚ := i.elim 0 (fun n=>((n:ℚ)+1)⁻¹)
theorem coord_rat (i : Index) : (coordRat i:ℝ)=coordinate i := by
  induction i using OnePoint.rec
  · change ((0:ℚ):ℝ)=0; norm_num
  · rename_i n; change (((((n:ℚ)+1)⁻¹:ℚ):ℝ))=_; push_cast; rfl
theorem coord_bounds (i : Index) : 0≤coordinate i ∧ coordinate i≤1 := by
  induction i using OnePoint.rec
  · exact ⟨le_rfl,zero_le_one⟩
  · rename_i n; change 0≤((n:ℝ)+1)⁻¹ ∧ ((n:ℝ)+1)⁻¹≤1
    exact ⟨by positivity,inv_le_one_of_one_le₀ (show 1≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
def side (b : Bool) : ℝ := if b then 1 else -1
def point (i : Index) : E := ⟨coordinate i/8,0⟩
def site (j : Index) (b : Bool) : E := ⟨sqrt 2*coordinate j/8,side b/4⟩
def chord (p : Pair) (t : ℝ) : E := (1-t) • point p.1.1 + t • site p.1.2 p.2
def mid (p : Pair) := chord p (1/2)
theorem chord_cont : Continuous (fun w : Pair×ℝ => chord w.1 w.2) := by
  have c : Continuous side := continuous_of_discreteTopology
  have p : Continuous point := Complex.equivRealProdCLM.symm.continuous.comp ((coordinate_cont.div_const 8).prodMk continuous_const)
  have s : Continuous (fun z : Index×Bool=>site z.1 z.2) := Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.mul (coordinate_cont.comp continuous_fst)).div_const 8).prodMk ((c.comp continuous_snd).div_const 4))
  apply Continuous.add
  · exact (continuous_const.sub continuous_snd).smul (p.comp (by fun_prop))
  · exact continuous_snd.smul (s.comp (f:=fun w : Pair×ℝ=>(w.1.1.2,w.1.2)) (by fun_prop))
theorem mid_cont : Continuous mid := chord_cont.comp (continuous_id.prodMk continuous_const)
theorem norm_point (i : Index) : ‖point i‖≤1 := by
  have h := Complex.norm_le_abs_re_add_abs_im (point i)
  change ‖point i‖≤|coordinate i/8|+|0| at h
  rw [abs_of_nonneg (div_nonneg (coord_bounds i).1 (by norm_num)),abs_zero,add_zero] at h
  linarith [(coord_bounds i).2]
theorem norm_site (i : Index) (b : Bool) : ‖site i b‖≤1 := by
  have h := Complex.norm_le_abs_re_add_abs_im (site i b)
  have q := mul_le_mul_of_nonneg_left (coord_bounds i).2 (sqrt_nonneg 2)
  have v := sq_sqrt (show (0:ℝ)≤2 by norm_num)
  change ‖site i b‖ ≤ |sqrt 2*coordinate i/8|+|side b/4| at h
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (sqrt_nonneg 2) (coord_bounds i).1) (by norm_num))] at h
  cases b <;> norm_num [side] at h <;> nlinarith [coord_bounds i]
theorem norm_chord (p : Pair) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ‖chord p t‖≤1 := by
  unfold chord
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  nlinarith [mul_le_mul_of_nonneg_left (norm_point p.1.1) (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left (norm_site p.1.2 p.2) ht.1]
theorem norm_mid (p : Pair) : ‖mid p‖<2 := (norm_chord p (by constructor <;> norm_num)).trans_lt (by norm_num)
theorem sum_unique {i j u v : Index} (e : coordinate i+sqrt 2*coordinate j=coordinate u+sqrt 2*coordinate v) :
    i=u ∧ j=v := by
  by_cases h : j=v
  · subst v;exact ⟨coordinate_inj (by linarith),rfl⟩
  exfalso
  apply irrational_sqrt_two
  refine ⟨(coordRat u-coordRat i)/(coordRat j-coordRat v),?_⟩
  push_cast
  simp only [coord_rat]
  apply (div_eq_iff (sub_ne_zero.mpr (coordinate_inj.ne h))).2
  linarith
theorem midpoint_rigid {p q : Pair} {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (e : mid p=chord q t) :
    p=q ∧ t=1/2 := by
  have hy := congrArg Complex.im e
  have hx := congrArg Complex.re e
  obtain ⟨⟨i,j⟩,s⟩ := p
  obtain ⟨⟨u,v⟩,f⟩ := q
  have vt := ht.1
  cases s <;> cases f <;> simp [mid,chord,point,site,side,Complex.real_smul] at hx hy
  all_goals first | exfalso;linarith only [hy,vt] | skip
  all_goals
    have hh : t=1/2 := by linarith only [hy]
    subst t
    obtain ⟨rfl,rfl⟩ := sum_unique (i:=i) (j:=j) (u:=u) (v:=v) (by linarith only [hx])
    exact ⟨rfl,by norm_num⟩
def tag (w : Label) : Pair := (((w.1.1:Index),(w.1.2:Index)),w.2)
theorem tag_inj : Function.Injective tag := by
  rintro ⟨⟨i,j⟩,b⟩ ⟨⟨u,v⟩,c⟩ h
  have e : (((i:Index),(j:Index)),b)=(((u:Index),(v:Index)),c) := h
  simpa using e
theorem tag_open : IsOpenMap tag :=
  (OnePoint.isOpenMap_coe.prodMap OnePoint.isOpenMap_coe).prodMap IsOpenMap.id
def safe (D : Set Label) : Set Pair := (tag '' D)ᶜ
theorem safe_closed (D : Set Label) : IsClosed (safe D) := (tag_open _ (isOpen_discrete _)).isClosed_compl
theorem safe_infty (D : Set Label) : (((∞,∞),false) : Pair)∈safe D := by
  rintro ⟨p,_,h⟩; exact OnePoint.coe_ne_infty p.1.1 (congrArg (fun z : Pair=>z.1.1) h)
theorem safe_tag (D : Set Label) (p : Label) : tag p∈safe D ↔ p∉D := by
  change tag p∉tag '' D ↔ _
  rw [tag_inj.mem_set_image]
def marked (D : Set Label) := mid '' safe Dᶜ
def strands (D : Set Label) := (fun w : Pair×ℝ => chord w.1 w.2) '' ((safe D) ×ˢ Icc 0 1)
theorem marked_closed (D : Set Label) : IsClosed (marked D) :=
  ((safe_closed _).isCompact.image mid_cont).isClosed
theorem strands_closed (D : Set Label) : IsClosed (strands D) :=
  (((safe_closed _).isCompact.prod isCompact_Icc).image chord_cont).isClosed
theorem marked_ne (D : Set Label) : (marked D).Nonempty := ⟨_,⟨_,safe_infty _,rfl⟩⟩
theorem strands_ne (D : Set Label) : (strands D).Nonempty :=
  ⟨_,⟨(((∞,∞),false),0),⟨safe_infty _,by norm_num⟩,rfl⟩⟩

def ink (D : Set Label) := {x : E | infDist x (marked D) < infDist x (strands D)} ∩ ball 0 2
def clear (D : Set Label) := {x : E | infDist x (strands D) < infDist x (marked D)}
theorem ink_open (D : Set Label) : IsOpen (ink D) :=
  (isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)).inter isOpen_ball
theorem clear_open (D : Set Label) : IsOpen (clear D) :=
  isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
theorem ink_mid (D : Set Label) {p} (hp : p∈D) : mid (tag p)∈ink D := by
  have mm : mid (tag p)∈marked D := ⟨_,(safe_tag _ _).mpr (by simpa),rfl⟩
  have ns : mid (tag p)∉strands D := by
    rintro ⟨⟨q,t⟩,⟨hq,ht⟩,e⟩
    have same := (midpoint_rigid ht e.symm).1
    rw [←same] at hq
    exact (safe_tag _ _).mp hq hp
  exact ⟨by change infDist (mid (tag p)) (marked D) < infDist _ (strands D); rw [infDist_zero_of_mem mm]; exact ((strands_closed D).notMem_iff_infDist_pos (strands_ne D)).mp ns,
    by simpa [Metric.mem_ball] using norm_mid (tag p)⟩
theorem clear_chord (D : Set Label) {p} (hp : p∉D) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    chord (tag p) t∈clear D := by
  have bel : chord (tag p) t∈strands D := ⟨(tag p,t),⟨(safe_tag _ _).mpr hp,ht⟩,rfl⟩
  have ne : chord (tag p) t∉marked D := by
    rintro ⟨q,hq,e⟩
    rw [(midpoint_rigid ht e).1] at hq
    exact (safe_tag _ _).mp hq hp
  change infDist (chord (tag p) t) (strands D) < infDist _ (marked D)
  rw [infDist_zero_of_mem bel]; exact ((marked_closed D).notMem_iff_infDist_pos (marked_ne D)).mp ne
end SurfaceComparison

namespace SurfaceComparison
open Set Finset Function Metric Filter
open scoped ContDiff Topology

/-- A uniform finite-order bound on the perturbation of the scalar metric tensor. -/
def SmallTensor (f : E → ℝ) (k : ℕ) (η : ℝ) :=
  ∃ b : Fin (k+1) → ℝ, (∀ (j : Fin (k+1)) x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖≤b j) ∧ ∑ j,b j<η

/-- Arbitrary countable labels on every cross chord are realized by a smooth bump field.
Its support avoids an open neighborhood of each entire unmarked chord. -/
theorem smooth_chord_coding (D : Set Label) (k : ℕ) {η : ℝ} (pos : 0<η) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ SmallTensor f k η ∧
    tsupport f ⊆ closedBall 0 2 ∧ (∀ x,0≤f x) ∧
    (∀ p∈D,0<f (mid (tag p))) ∧
    ∀ p∉D, ∀ t∈Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 (chord (tag p) t),f x=0 := by
  classical
  obtain ⟨g,hs,sm,unit⟩ := (ink_open D).exists_contDiff_support_eq (n:=⊤)
  have sub : support g ⊆ closedBall 0 2 := by rw [hs]; exact fun _ h => ball_subset_closedBall h.2
  have ts : tsupport g ⊆ closedBall 0 2 := closure_minimal sub isClosed_closedBall
  have co : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) sub
  have one (j : Fin (k+1)) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) g x‖≤C := by
    apply Continuous.bounded_above_of_compact_support
    · exact sm.continuous_iteratedFDeriv (by simp)
    · exact co.iteratedFDeriv _
  choose b hb using one
  let C := 1+∑ j, |b j|
  have cp : 0<C := by dsimp [C]; positivity
  have bd (j : Fin (k+1)) (x : E) : ‖iteratedFDeriv ℝ (j:ℕ) g x‖≤C := by
    have := single_le_sum (s:=univ) (fun i _ => abs_nonneg (b i)) (mem_univ j)
    dsimp [C]; linarith [hb j x,le_abs_self (b j)]
  let ε := η/(2*((k:ℝ)+1)*C)
  have ep : 0<ε := by dsimp [ε]; positivity
  refine ⟨fun x => ε • g x,sm.const_smul ε,⟨fun _ => ε*C,?_,?_⟩,?_,?_,?_,?_⟩
  · intro j x
    have cj : ContDiff ℝ (j:ℕ) g := sm.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' cj.contDiffAt,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
    exact mul_le_mul_of_nonneg_left (bd j x) ep.le
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    dsimp [ε]; field_simp [cp.ne']; nlinarith [mul_pos pos (show 0<(k:ℝ)+1 by positivity)]
  · exact closure_minimal (fun x hx => sub (fun h => hx (by simp [h]))) isClosed_closedBall
  · intro x; exact mul_nonneg ep.le (unit (mem_range_self x)).1
  · intro p hp
    have h := ink_mid D hp
    rw [←hs] at h
    exact mul_pos ep (lt_of_le_of_ne (unit (mem_range_self _)).1 h.symm)
  · intro p hp t ht
    filter_upwards [(clear_open D).mem_nhds (clear_chord D hp ht)] with x hx
    have h : x∉support g := by
      rw [hs]; intro e; exact (not_lt_of_ge (show infDist x (strands D) < infDist x (marked D) from hx).le) e.1
    simp [notMem_support.mp h]
end SurfaceComparison

namespace SurfaceComparison
open Set Metric Filter Function
open scoped ContDiff Topology

/-- The two periods of the side-ten flat two-torus. -/
def shift : (ℤ×ℤ) →+ E where
  toFun v := ⟨10*(v.1:ℝ),10*(v.2:ℝ)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intro x y; apply Complex.ext <;> simp [mul_add]

def periods : AddSubgroup E := shift.range
abbrev Torus := E ⧸ periods
def project (x : E) : Torus := x
theorem period_gap {z : E} (hz : z∈periods) (small : ‖z‖<10) : z=0 := by
  obtain ⟨⟨u,v⟩,rfl⟩ := hz
  have each (k : ℤ) (h : |10*(k:ℝ)|<10) : k=0 := by
    have a := (abs_lt.mp h).1; have b := (abs_lt.mp h).2
    have a' : (-1:ℝ)<k := by linarith
    have b' : (k:ℝ)<1 := by linarith
    have ai : (-1:ℤ)<k := by exact_mod_cast a'
    have bi : k<(1:ℤ) := by exact_mod_cast b'
    omega
  have u0 := each u ((Complex.abs_re_le_norm _).trans_lt small)
  have v0 := each v ((Complex.abs_im_le_norm _).trans_lt small)
  subst u;subst v;exact shift.map_zero

theorem unique_near {x z z' : E} (hz : z∈periods) (hz' : z'∈periods)
    (h : dist x z<4) (h' : dist x z'<4) : z=z' := by
  apply sub_eq_zero.mp
  apply period_gap (periods.sub_mem hz hz')
  rw [←dist_eq_norm]
  linarith [dist_triangle_left z z' x]

def nearCenters (x : E) := {z : E | z∈periods ∧ dist x z<4}
def tiled (f : E → ℝ) (x : E) : ℝ := by
  classical
  exact if h : (nearCenters x).Nonempty then f (x-h.choose) else 0

theorem tiled_near (f : E → ℝ) {x z : E} (hz : z∈periods) (h : dist x z<4) :
    tiled f x=f (x-z) := by
  have ex : (nearCenters x).Nonempty := ⟨z,hz,h⟩
  unfold tiled; rw [dite_eq_left ex,unique_near ex.choose_spec.1 hz ex.choose_spec.2 h]
theorem tiled_nonneg {f : E → ℝ} (nonneg : ∀ x,0≤f x) (x : E) : 0≤tiled f x := by
  unfold tiled; split <;> simp_all
theorem tiled_shift (f : E → ℝ) {z : E} (hz : z∈periods) (x : E) :
    tiled f (x+z)=tiled f x := by
  classical
  by_cases h : (nearCenters x).Nonempty
  · obtain ⟨b,hb,db⟩ := h
    rw [tiled_near f (periods.add_mem hb hz) (by simpa using db : dist (x+z) (b+z)<4),tiled_near f hb db]
    simp
  · have h' : ¬(nearCenters (x+z)).Nonempty := by
      rintro ⟨b,hb,db⟩
      apply h; refine ⟨b-z,periods.sub_mem hb hz,?_⟩
      rwa [dist_eq_norm,sub_sub_eq_add_sub,← dist_eq_norm]
    simp [tiled,h,h']

theorem tiled_local {f : E → ℝ} (support : tsupport f⊆closedBall 0 2) (x : E) :
    (∃ z : E, tiled f =ᶠ[𝓝 x] fun u => f (u-z)) ∨ tiled f =ᶠ[𝓝 x] fun _ => 0 := by
  classical
  by_cases h : (nearCenters x).Nonempty
  · obtain ⟨b,hb,db⟩ := h
    left; refine ⟨b,?_⟩
    filter_upwards [isOpen_ball.mem_nhds (show x∈ball b 4 from db)] with y hy
    exact tiled_near f hb hy
  · right
    filter_upwards [Metric.ball_mem_nhds x (show 0<(1:ℝ) by norm_num)] with y hy
    unfold tiled; split
    · rename_i ex
      by_contra! ne
      have le := support (subset_tsupport _ (show y-ex.choose∈Function.support f from ne))
      have le' : dist y ex.choose≤2 := by simpa [Metric.mem_closedBall,dist_eq_norm] using le
      apply h; refine ⟨_,ex.choose_spec.1,?_⟩
      change dist y x<1 at hy
      linarith [dist_triangle_left x ex.choose y,dist_comm x y,dist_comm y ex.choose]
    · rfl

theorem tiled_smooth {f : E → ℝ} (sm : ContDiff ℝ ∞ f) (support : tsupport f⊆closedBall 0 2) :
    ContDiff ℝ ∞ (tiled f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases tiled_local support x with ⟨z,h⟩ | h
  · exact (sm.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

theorem tiled_small {f : E → ℝ} {k : ℕ} {η : ℝ} (small : SmallTensor f k η)
    (support : tsupport f⊆closedBall 0 2) : SmallTensor (tiled f) k η := by
  obtain ⟨b,bd,bs⟩ := small
  refine ⟨b,?_,bs⟩
  intro j x
  rcases tiled_local support x with ⟨z,h⟩ | h
  · rw [(h.iteratedFDeriv (𝕜:=ℝ) (j:ℕ)).eq_of_nhds,iteratedFDeriv_comp_sub]
    exact bd _ _
  · rw [(h.iteratedFDeriv (𝕜:=ℝ) (j:ℕ)).eq_of_nhds,iteratedFDeriv_fun_zero]
    simpa using (norm_nonneg _).trans (bd j x)
end SurfaceComparison

namespace SurfaceComparison
open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology ContDiff

def baseSpeed (γ : ℝ → E) (t : ℝ) := ‖deriv γ t‖
def travel (w : E → ℝ) (γ : ℝ → E) (a b : ℝ) := ∫ t in a..b, w (γ t)*baseSpeed γ t
def acc (γ : ℝ → E) (s : ℝ) := ∫ t in 0..s, baseSpeed γ t
def excess (w : E → ℝ) (γ : ℝ → E) (s : ℝ) := ∫ t in 0..s, (w (γ t)-1)*baseSpeed γ t

theorem speed_cont {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) : Continuous (baseSpeed γ) :=
  (hc.continuous_deriv (by norm_num)).norm
theorem acc_cont {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) : Continuous (acc γ) :=
  intervalIntegral.continuous_primitive (fun _ _ => (speed_cont hc).intervalIntegrable ..) _
theorem acc_diff {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) (s t : ℝ) :
    acc γ t-acc γ s=∫ u in s..t, baseSpeed γ u :=
  integral_interval_sub_left ((speed_cont hc).intervalIntegrable ..) ((speed_cont hc).intervalIntegrable ..)
theorem base_bound {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) {s t : ℝ} (h : s≤t) :
    dist (γ s) (γ t) ≤ acc γ t-acc γ s := by
  rw [dist_comm,dist_eq_norm,acc_diff hc]
  have e := integral_deriv_eq_sub (a:=s) (b:=t) (fun x _ => (hc.differentiable (by norm_num)).differentiableAt (x:=x))
    ((hc.continuous_deriv (by norm_num)).intervalIntegrable ..)
  rw [←e]; exact intervalIntegral.norm_integral_le_integral_norm h

theorem acc_mono {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) : Monotone (acc γ) :=
  fun _ _ h => sub_nonneg.mp ((dist_nonneg).trans (base_bound hc h))
theorem excess_diff {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) {w : E → ℝ} (wc : Continuous w) {s t c : ℝ}
    (st : s≤t) (bound : ∀ u∈Icc s t,1+c≤w (γ u)) :
    c*(acc γ t-acc γ s)≤excess w γ t-excess w γ s := by
  have cont : Continuous (fun u => (w (γ u)-1)*baseSpeed γ u) := ((wc.comp hc.continuous).sub continuous_const).mul (speed_cont hc)
  rw [acc_diff hc,excess,excess,integral_interval_sub_left (cont.intervalIntegrable ..) (cont.intervalIntegrable ..),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on st ((continuous_const.mul (speed_cont hc)).intervalIntegrable ..)
    (cont.intervalIntegrable ..)
  intro u hu; exact mul_le_mul_of_nonneg_right (by linarith [bound u hu]) (norm_nonneg _)

theorem travel_split {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) {w : E → ℝ} (wc : Continuous w) (t : ℝ) :
    travel w γ 0 t=acc γ t+excess w γ t := by
  have cont : Continuous (fun u => (w (γ u)-1)*baseSpeed γ u) := ((wc.comp hc.continuous).sub continuous_const).mul (speed_cont hc)
  unfold travel acc excess; rw [←integral_add ((speed_cont hc).intervalIntegrable ..) (cont.intervalIntegrable ..)]
  apply integral_congr; intro u _; dsimp; ring

theorem midpoint_identity (p : Pair) : mid p=midpoint ℝ (point p.1.1) (site p.1.2 p.2) := by
  simp only [mid,chord,midpoint_eq_smul_add,smul_add,invOf_eq_inv]
  norm_num

/-- A positive speed-cost perturbation at a diameter midpoint gives a uniform strict
increase in travel lengths, also for endpoints in a neighborhood of the original pair. -/
theorem barrier {w : E → ℝ} (wc : Continuous w) (w1 : ∀ x,1≤w x) (p : Pair) (L : ℝ) (Lpos : 0<L) (Lle : L≤2) (hd : dist (point p.1.1) (site p.1.2 p.2)=L) (rise : 1<w (mid p)) :
    ∃ d : ℝ,0<d ∧ ∀ γ : ℝ → E, ContDiff ℝ 1 γ → dist (γ 0) (point p.1.1)≤d →
      dist (γ 1) (site p.1.2 p.2)≤d → L+d≤travel w γ 0 1 := by
  let c := (w (mid p)-1)/2
  have cp : 0<c := by dsimp [c]; linarith
  obtain ⟨r,rp,rb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const wc).mem_nhds
    (show 1+c<w (mid p) by dsimp [c]; linarith))
  let h := min (min (L/16) (1/16:ℝ)) (r^2/200)
  have hp : 0<h := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hL : h≤L/16 := (min_le_left ..).trans (min_le_left ..)
  have hs : h≤1/16 := (min_le_left ..).trans (min_le_right ..); have hq : h≤r^2/200 := min_le_right ..
  let d := min (h/4) (c*h/4)
  have dp : 0<d := lt_min (by positivity) (by positivity)
  have dh : d≤h/4 := min_le_left ..; have dc : d≤c*h/4 := min_le_right ..
  refine ⟨d,dp,?_⟩
  intro γ hc left right
  have az : acc γ 0=0 := by simp [acc]
  have gz : excess w γ 0=0 := by simp [excess]
  have mono := acc_mono hc
  have gm : Monotone (excess w γ) := by
    intro s t le
    have := excess_diff hc wc (c:=0) le (fun u _ => by simpa using w1 (γ u))
    simpa using this
  have gpos := gm (show (0:ℝ)≤1 by norm_num)
  rw [gz] at gpos
  have low : L-2*d≤acc γ 1 := by
    have a := dist_triangle4 (point p.1.1) (γ 0) (γ 1) (site p.1.2 p.2)
    rw [hd,dist_comm (point p.1.1) (γ 0)] at a
    linarith [base_bound hc (s:=0) (t:=1) (by norm_num)]
  rw [travel_split hc wc]
  by_contra! bad
  obtain ⟨s,hsI,es⟩ : L/2-h∈acc γ '' Icc (0:ℝ) 1 :=
    intermediate_value_Icc zero_le_one (acc_cont hc).continuousOn (by rw [az]; constructor <;> linarith)
  obtain ⟨t,htI,et⟩ : L/2+h∈acc γ '' Icc (0:ℝ) 1 :=
    intermediate_value_Icc zero_le_one (acc_cont hc).continuousOn (by rw [az]; constructor <;> linarith)
  have st : s≤t := by
    by_contra! z
    have := mono z.le; linarith
  have loc (u : ℝ) (hu : u∈Icc s t) : 1+c≤w (γ u) := by
    apply le_of_lt; apply rb
    have A := mono hu.1; have B := mono hu.2
    have dp1 := dist_triangle (γ u) (γ 0) (point p.1.1)
    rw [dist_comm (γ u) (γ 0)] at dp1
    have lo := base_bound hc (hsI.1.trans hu.1)
    have dq1 := dist_triangle (γ u) (γ 1) (site p.1.2 p.2)
    have hi := base_bound hc (hu.2.trans htI.2)
    have up : dist (γ u) (point p.1.1)≤L/2+3*h := by linarith
    have uq : dist (γ u) (site p.1.2 p.2)≤L/2+3*h := by linarith
    have sq := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (γ u) (point p.1.1) (site p.1.2 p.2)
    rw [hd,←midpoint_identity] at sq
    have p2 := pow_le_pow_left₀ dist_nonneg up 2; have q2 := pow_le_pow_left₀ dist_nonneg uq 2
    change dist (γ u) (mid p)<r
    by_contra! no
    have r2 := pow_le_pow_left₀ rp.le no 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hp.le,mul_nonneg (sub_nonneg.mpr Lle) hp.le]
  have gain := excess_diff hc wc st loc
  rw [es,et] at gain
  have g₁ := gm hsI.1; have g₂ := gm htI.2
  nlinarith

end SurfaceComparison

namespace SurfaceComparison
open Set Filter Metric MeasureTheory intervalIntegral
open scoped ContDiff Topology

def segment (x y : E) (t : ℝ) := (1-t) • x+t • y

def costs (w : E → ℝ) (x y : E) : Set ℝ :=
  {l | ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ γ 0=x ∧ γ 1=y ∧ travel w γ 0 1=l}
def lengthDist (w : E → ℝ) (x y : E) := sInf (costs w x y)
def weight (f : E → ℝ) (x : E) := Real.sqrt (1+f x)

theorem seg_cont (x y : E) : ContDiff ℝ 1 (segment x y) := by unfold segment; fun_prop
theorem seg_deriv (x y : E) (t : ℝ) : deriv (segment x y) t=y-x := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).smul_const x).add ((hasDerivAt_id' t).smul_const y)
  change HasDerivAt (segment x y) ((0-1:ℝ) • x + (1:ℝ) • y) t at h
  simpa [sub_eq_neg_add,add_comm] using h.deriv

theorem path_cost_nonneg {w : E → ℝ} (w0 : ∀ z,0≤w z) (γ : ℝ → E) :
    0≤travel w γ 0 1 := integral_nonneg zero_le_one (fun _ _ => mul_nonneg (w0 _) (norm_nonneg _))
theorem costs_ne (w : E → ℝ) (x y : E) : (costs w x y).Nonempty :=
  ⟨_,segment x y,seg_cont x y,by simp [segment],by simp [segment],rfl⟩
theorem seg_cost {w : E → ℝ} (w0 : ∀ z,0≤w z) (x y : E) (h : ∀ t∈Icc (0:ℝ) 1,w (segment x y t)=1) :
    lengthDist w x y≤dist x y := by
  have e : travel w (segment x y) 0 1=dist x y := by
    unfold travel
    calc
      _ = ∫ _ in (0:ℝ)..1,dist x y := by
        apply integral_congr; intro t ht
        dsimp only
        rw [h t (by simpa using ht),one_mul,baseSpeed,seg_deriv,dist_comm x y,dist_eq_norm]
      _ = _ := by simp
  apply csInf_le (a:=dist x y) (s:=costs w x y)
  · refine ⟨0,?_⟩
    intro l hl
    obtain ⟨γ,_,_,_,e⟩ := hl
    rw [←e]; exact path_cost_nonneg w0 γ
  · exact ⟨segment x y,seg_cont _ _,by simp [segment],by simp [segment],e⟩

/-- Length spectrum on the flat torus: take every C¹ lifted path between
representatives of the two endpoints, including every winding class. -/
def torusCosts (w : E → ℝ) (x y : Torus) : Set ℝ :=
  {l | ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ project (γ 0)=x ∧ project (γ 1)=y ∧ travel w γ 0 1=l}
def torusDist (w : E → ℝ) (x y : Torus) := sInf (torusCosts w x y)

theorem cost_subset (w : E → ℝ) (x y : E) : costs w x y⊆torusCosts w (project x) (project y) := by
  rintro _ ⟨γ,hc,h0,h1,rfl⟩; exact ⟨γ,hc,congrArg project h0,congrArg project h1,rfl⟩
theorem bounded_cost {w : E → ℝ} (w1 : ∀ z,1≤w z) {x y : E} : BddBelow (costs w x y) := by
  refine ⟨0,?_⟩
  rintro _ ⟨γ,_,_,_,rfl⟩; exact path_cost_nonneg (fun z => zero_le_one.trans (w1 z)) γ
theorem torus_le_cover {w : E → ℝ} (w1 : ∀ z,1≤w z) (x y : E) :
    torusDist w (project x) (project y)≤lengthDist w x y := by
  apply csInf_le_csInf _ (costs_ne w x y) (cost_subset _ _ _)
  refine ⟨0,?_⟩; rintro _ ⟨γ,_,_,_,rfl⟩
  exact path_cost_nonneg (fun z => zero_le_one.trans (w1 z)) γ

theorem cost_ge_dist {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z)
    {γ : ℝ → E} (hc : ContDiff ℝ 1 γ) : dist (γ 0) (γ 1)≤travel w γ 0 1 := by
  have e := excess_diff hc wc (c:=0) zero_le_one (fun u _ => by simpa using w1 (γ u))
  have a := base_bound hc (s:=0) (t:=1) zero_le_one
  rw [travel_split hc wc]
  simp [acc,excess] at a e ⊢
  linarith

theorem length_shift {w : E → ℝ} (per : ∀ z∈periods,∀ x,w (x+z)=w x)
    (γ : ℝ → E) {z : E} (hz : z∈periods) :
    travel w (fun t => γ t+z) 0 1=travel w γ 0 1 := by
  unfold travel
  apply integral_congr; intro t _
  change w (γ t+z)*‖deriv (fun u => γ u+z) t‖=w (γ t)*‖deriv γ t‖
  rw [deriv_add_const,per z hz]

theorem no_winding_shortcut {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z)
    (per : ∀ z∈periods,∀ x,w (x+z)=w x) {x y : E} (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    {L : ℝ} (hL : L≤2) (gap : L<lengthDist w x y) : L<torusDist w (project x) (project y) := by
  let b := min (lengthDist w x y) 3
  have bp : L<b := lt_min gap (by linarith)
  apply bp.trans_le (le_csInf ((costs_ne _ _ _).mono (cost_subset w x y)) ?_)
  rintro l ⟨γ,hc,h0,h1,rfl⟩
  have u : x-γ 0∈periods := QuotientAddGroup.eq_iff_sub_mem.mp h0.symm
  have v : γ 1-y∈periods := QuotientAddGroup.eq_iff_sub_mem.mp h1
  let z := x-γ 0
  let ζ (t : ℝ) := γ t+z
  have sc : ContDiff ℝ 1 ζ := hc.add contDiff_const
  have zero : ζ 0=x := by dsimp [ζ,z]; abel
  have terminal : ζ 1-y∈periods := by
    have e : ζ 1-y=(γ 1-y)+z := by dsimp [ζ]; abel
    rw [e]; exact periods.add_mem v u
  have same : travel w ζ 0 1=travel w γ 0 1 := length_shift per γ u
  rw [←same]
  by_cases endpt : ζ 1=y
  · exact (min_le_left _ _).trans (csInf_le (bounded_cost w1)
      (show travel w ζ 0 1∈costs w x y from ⟨ζ,sc,zero,endpt,rfl⟩))
  · have big : 10≤‖ζ 1-y‖ := by
      by_contra! small
      exact endpt (sub_eq_zero.mp (period_gap terminal small))
    have a := cost_ge_dist wc w1 sc
    have d := dist_triangle (ζ 1) x y
    rw [←dist_eq_norm] at big
    rw [zero,dist_comm x (ζ 1)] at a
    have upper := dist_le_norm_add_norm x y
    exact (min_le_right _ _).trans (by linarith)


end SurfaceComparison

namespace SurfaceComparison
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
def penalized : Set Label := {p | if p.2 then p.1.1∉(Encodable.decode (α:=Finset ℕ) p.1.2).getD ∅
                                else p.1.1∈(Encodable.decode (α:=Finset ℕ) p.1.2).getD ∅}
theorem crossed_pos (p : Pair) : 0<dist (point p.1.1) (site p.1.2 p.2) := by
  apply dist_pos.mpr; intro h
  have hi := congrArg Complex.im h
  cases e : p.2 <;> norm_num [point,site,side,e] at hi
theorem reflected_dist (i j : Index) : dist (point i) (site j false)=dist (point i) (site j true) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,point,site,side]
  ring

/-- In dimension two the metric (1+F)g_flat descends to the lattice quotient. For a single
choice of F every labelling of every initial finite probe set is realized by a strict pair
of distance comparisons in the actual lifted-path distance. -/
theorem flat_torus_comparisons (k : ℕ) {η : ℝ} (ε : 0<η) :
    ∃ F : ℂ→ℝ, ContDiff ℝ ∞ F ∧ SmallTensor F k η ∧
      (∀ z∈periods,∀ x,F (x+z)=F x) ∧ (∀ x,0≤F x) ∧
      ∀ n (S : Finset (Fin n)),∃ a b : Torus,∀ i : Fin n,
        let x := project (point (i.val:Index))
        (i∈S → torusDist (weight F) x a < torusDist (weight F) x b) ∧
        (i∉S → torusDist (weight F) x b < torusDist (weight F) x a) := by
  obtain ⟨f,sm,small,hk,nn,rise,flat⟩ := smooth_chord_coding penalized k ε
  let F := tiled f
  have Smo := tiled_smooth sm hk
  have w1 (x : E) : 1≤weight F x := Real.one_le_sqrt.mpr (by linarith [tiled_nonneg nn x])
  have wc : Continuous (weight F) := Real.continuous_sqrt.comp (continuous_const.add Smo.continuous)
  have per (z : E) (hz : z∈periods) (x : E) : weight F (x+z)=weight F x := by simp [weight,F,tiled_shift f hz]
  have localEq {x : E} (hx : ‖x‖<4) : F x=f x := by
    simpa using tiled_near f periods.zero_mem (show dist x 0<4 by simpa using hx)
  let d (p : Pair) := dist (point p.1.1) (site p.1.2 p.2)
  let D (p : Pair) := torusDist (weight F) (project (point p.1.1)) (project (site p.1.2 p.2))
  have strict (p : Label) (hp : p∈penalized) : d (tag p)<D (tag p) := by
    let q := tag p
    have hL : d q≤2 := by
      exact (dist_le_norm_add_norm _ _).trans (by linarith [norm_point q.1.1,norm_site q.1.2 q.2])
    apply no_winding_shortcut wc w1 per (norm_point q.1.1) (norm_site q.1.2 q.2) hL
    have positive : 1<weight F (mid q) := by
      unfold weight;rw [localEq ((norm_mid q).trans (by norm_num))]
      exact lt_of_not_ge fun h=>(not_lt_of_ge (Real.sqrt_le_one.mp h)) (by linarith [rise p hp])
    obtain ⟨δ,pos,bound⟩ := barrier wc w1 q (d q) (crossed_pos q) hL rfl positive
    apply (lt_add_of_pos_right _ pos).trans_le (le_csInf (costs_ne _ _ _) ?_)
    rintro l ⟨γ,hγ,h0,h1,rfl⟩
    exact bound γ hγ (by simpa [h0] using pos.le) (by simpa [h1] using pos.le)
  have same (p : Label) (hp : p∉penalized) : D (tag p)≤d (tag p) := by
    refine (torus_le_cover w1 _ _).trans (seg_cost (fun x=>zero_le_one.trans (w1 x)) _ _ ?_)
    intro t ht
    change weight F (chord (tag p) t)=1
    simp [weight,localEq ((norm_chord _ ht).trans_lt (by norm_num)),(flat p hp t ht).self_of_nhds]
  refine ⟨F,Smo,tiled_small small hk,fun z hz x=>tiled_shift f hz x,tiled_nonneg nn,?_⟩
  intro n S
  let j := Encodable.encode (S.image Fin.val)
  refine ⟨project (site (j:Index) true),project (site (j:Index) false),?_⟩
  intro i
  let q (b : Bool) : Label := ((i.val,j),b)
  have tr : q true∈penalized ↔ i∉S := by simp [q,penalized,j,Fin.val_inj]
  have fa : q false∈penalized ↔ i∈S := by simp [q,penalized,j,Fin.val_inj]
  have eq : d (tag (q false))=d (tag (q true)) := reflected_dist _ _
  constructor
  · intro hi
    exact (same _ (fun h=>tr.mp h hi)).trans_lt (eq ▸ strict _ (fa.mpr hi))
  · intro hi
    exact (same _ (fun h=>hi (fa.mp h))).trans_lt (eq.symm ▸ strict _ (tr.mpr hi))
end SurfaceComparison
