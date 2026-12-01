module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Logic.Equiv.Finset

@[expose] public section
noncomputable section

namespace PinchedBalls
open Set Filter Metric
open scoped Topology OnePoint

abbrev Index := OnePoint ℕ
abbrev Pair := Index × Index
abbrev E := WithLp 2 (ℂ × ℂ)
def coordinate (a : Index) : ℝ := a.elim 0 (fun j => ((j : ℝ) + 1)⁻¹)
theorem coordinate_cont : Continuous coordinate := by
  apply (OnePoint.continuous_iff_from_nat _).mpr
  change Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹) atTop (𝓝 0)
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

def direction (a : Index) : ℂ :=
  let t := coordinate a
  ⟨(1-t^2)/(1+t^2), 2*t/(1+t^2)⟩
theorem dir_cont : Continuous direction := by
  have hc := coordinate_cont
  apply Complex.equivRealProdCLM.symm.continuous.comp (f:=fun i => ((1-coordinate i^2)/(1+coordinate i^2), 2*coordinate i/(1+coordinate i^2)))
  fun_prop (disch := intro x; positivity)
theorem dir_norm (a : Index) : ‖direction a‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm]
  simp only [direction,Complex.normSq_apply]
  field_simp [show 1+coordinate a^2≠0 by positivity]; ring
theorem dir_inj : Function.Injective direction := by
  have extract (a : Index) : (direction a).im/(1+(direction a).re)=coordinate a := by
    dsimp [direction]; field_simp [show 1+coordinate a^2≠0 by positivity]; ring
  intro a b eq; apply coordinate_inj
  rw [←extract a,←extract b,eq]

def point (a : Index) : E := WithLp.toLp 2 ((3/5:ℝ) • direction a,0)
def site (b : Index) : E := WithLp.toLp 2 (0,(4/5:ℝ) • direction b)
def chord (p : Pair) (t : ℝ) : E := (1-t) • point p.1 + t • site p.2
def mid (p : Pair) := chord p (1/2)
theorem point_cont : Continuous point := by
  unfold point; exact (WithLp.prod_continuous_toLp 2 ℂ ℂ).comp ((dir_cont.const_smul (3/5:ℝ)).prodMk continuous_const)
theorem site_cont : Continuous site := by
  unfold site; exact (WithLp.prod_continuous_toLp 2 ℂ ℂ).comp (continuous_const.prodMk (dir_cont.const_smul (4/5:ℝ)))
theorem chord_cont : Continuous (fun w : Pair×ℝ => chord w.1 w.2) :=
  ((continuous_const.sub continuous_snd).smul (point_cont.comp (continuous_fst.comp continuous_fst))).add
    (continuous_snd.smul (site_cont.comp (continuous_snd.comp continuous_fst)))
theorem mid_cont : Continuous mid := chord_cont.comp (continuous_id.prodMk continuous_const)
theorem unit_cross (p : Pair) : dist (point p.1) (site p.2)=1 := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(3/5:ℝ) • direction p.1 - 0‖^2+‖0-(4/5:ℝ) • direction p.2‖^2=1^2
  simp [dir_norm]; norm_num
theorem norm_mid (p : Pair) : ‖mid p‖<2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (mid p)
  change ‖mid p‖^2 = ‖(1-1/2:ℝ) • ((3/5:ℝ) • direction p.1)+(1/2:ℝ) • (0:ℂ)‖^2 +
    ‖(1-1/2:ℝ) • (0:ℂ)+(1/2:ℝ) • ((4/5:ℝ) • direction p.2)‖^2 at h
  simp [dir_norm] at h
  norm_num at h; nlinarith [sq_nonneg (‖mid p‖-2)]

/-- No other cross chord contains a chosen midpoint, including chords at limit parameters. -/
theorem midpoint_rigid {p q : Pair} {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (e : mid p=chord q t) :
    p=q ∧ t=1/2 := by
  have hx := congrArg (fun w : E => (WithLp.ofLp w).1) e
  have hy := congrArg (fun w : E => (WithLp.ofLp w).2) e
  change (1-1/2:ℝ) • ((3/5:ℝ) • direction p.1)+(1/2:ℝ) • (0:ℂ) =
    (1-t) • ((3/5:ℝ) • direction q.1)+t • (0:ℂ) at hx
  change (1-1/2:ℝ) • (0:ℂ)+(1/2:ℝ) • ((4/5:ℝ) • direction p.2) =
    (1-t) • (0:ℂ)+t • ((4/5:ℝ) • direction q.2) at hy
  simp only [smul_zero,zero_add,add_zero,smul_smul] at hx hy
  have hn := congrArg norm hy
  simp only [norm_smul,Real.norm_eq_abs,dir_norm,mul_one,abs_mul,abs_of_nonneg ht.1] at hn
  have et : t=1/2 := by norm_num at hn; linarith
  subst t; refine ⟨Prod.ext (dir_inj ?_) (dir_inj ?_),rfl⟩
  · exact (smul_right_injective ℂ (by norm_num : (1-1/2:ℝ)*(3/5)≠0)) hx
  · exact (smul_right_injective ℂ (by norm_num : (1/2:ℝ)*(4/5)≠0)) hy

def tag (w : ℕ×ℕ) : Pair := ((w.1 : Index),(w.2 : Index))
theorem tag_inj : Function.Injective tag := fun _ _ h =>
  Prod.ext (OnePoint.coe_injective (congrArg Prod.fst h)) (OnePoint.coe_injective (congrArg Prod.snd h))
theorem tag_open : IsOpenMap tag :=
  OnePoint.isOpenMap_coe.prodMap OnePoint.isOpenMap_coe
def safe (D : Set (ℕ×ℕ)) : Set Pair := (tag '' D)ᶜ
theorem safe_closed (D : Set (ℕ×ℕ)) : IsClosed (safe D) := (tag_open _ (isOpen_discrete _)).isClosed_compl
theorem safe_infty (D : Set (ℕ×ℕ)) : ((∞,∞) : Pair)∈safe D := by
  rintro ⟨p,_,h⟩; exact OnePoint.coe_ne_infty p.1 (congrArg Prod.fst h)
theorem safe_tag (D : Set (ℕ×ℕ)) (p : ℕ×ℕ) : tag p∈safe D ↔ p∉D := by
  change tag p∉tag '' D ↔ _
  rw [tag_inj.mem_set_image]
def marked (D : Set (ℕ×ℕ)) := mid '' safe Dᶜ
def strands (D : Set (ℕ×ℕ)) := (fun w : Pair×ℝ => chord w.1 w.2) '' ((safe D) ×ˢ Icc 0 1)
theorem marked_closed (D : Set (ℕ×ℕ)) : IsClosed (marked D) :=
  ((safe_closed _).isCompact.image mid_cont).isClosed
theorem strands_closed (D : Set (ℕ×ℕ)) : IsClosed (strands D) :=
  (((safe_closed _).isCompact.prod isCompact_Icc).image chord_cont).isClosed
theorem marked_ne (D : Set (ℕ×ℕ)) : (marked D).Nonempty := ⟨_,⟨_,safe_infty _,rfl⟩⟩
theorem strands_ne (D : Set (ℕ×ℕ)) : (strands D).Nonempty :=
  ⟨_,⟨((∞,∞),0),⟨safe_infty _,by norm_num⟩,rfl⟩⟩

def ink (D : Set (ℕ×ℕ)) := {x : E | infDist x (marked D) < infDist x (strands D)} ∩ ball 0 2
def clear (D : Set (ℕ×ℕ)) := {x : E | infDist x (strands D) < infDist x (marked D)}
theorem ink_open (D : Set (ℕ×ℕ)) : IsOpen (ink D) :=
  (isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)).inter isOpen_ball
theorem clear_open (D : Set (ℕ×ℕ)) : IsOpen (clear D) :=
  isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
theorem ink_mid (D : Set (ℕ×ℕ)) {p} (hp : p∈D) : mid (tag p)∈ink D := by
  have mm : mid (tag p)∈marked D := ⟨_,(safe_tag _ _).mpr (by simpa),rfl⟩
  have ns : mid (tag p)∉strands D := by
    rintro ⟨⟨q,t⟩,⟨hq,ht⟩,e⟩
    have same := (midpoint_rigid ht e.symm).1
    rw [←same] at hq
    exact (safe_tag _ _).mp hq hp
  exact ⟨by change infDist (mid (tag p)) (marked D) < infDist _ (strands D); rw [infDist_zero_of_mem mm]; exact ((strands_closed D).notMem_iff_infDist_pos (strands_ne D)).mp ns,
    by simpa [Metric.mem_ball] using norm_mid (tag p)⟩
theorem clear_chord (D : Set (ℕ×ℕ)) {p} (hp : p∉D) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    chord (tag p) t∈clear D := by
  have bel : chord (tag p) t∈strands D := ⟨(tag p,t),⟨(safe_tag _ _).mpr hp,ht⟩,rfl⟩
  have ne : chord (tag p) t∉marked D := by
    rintro ⟨q,hq,e⟩
    rw [(midpoint_rigid ht e).1] at hq
    exact (safe_tag _ _).mp hq hp
  change infDist (chord (tag p) t) (strands D) < infDist _ (marked D)
  rw [infDist_zero_of_mem bel]; exact ((marked_closed D).notMem_iff_infDist_pos (marked_ne D)).mp ne
end PinchedBalls

namespace PinchedBalls
open Set Finset Function Metric Filter
open scoped ContDiff Topology

/-- A uniform finite-order bound on the perturbation of the scalar metric tensor. -/
def SmallTensor (f : E → ℝ) (k : ℕ) (η : ℝ) :=
  ∃ b : Fin (k+1) → ℝ, (∀ (j : Fin (k+1)) x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖≤b j) ∧ ∑ j,b j<η

/-- Arbitrary countable labels on every cross chord are realized by a smooth bump field.
Its support avoids an open neighborhood of each entire unmarked chord. -/
theorem smooth_chord_coding (D : Set (ℕ×ℕ)) (k : ℕ) {η : ℝ} (pos : 0<η) :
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
end PinchedBalls

namespace PinchedBalls
open Set Metric Filter Function
open scoped ContDiff Topology

/-- The four Euclidean coordinate periods of the side-ten torus. -/
def shift : (Fin 4 → ℤ) →+ E where
  toFun v := WithLp.toLp 2 (⟨10*(v 0:ℝ),10*(v 1:ℝ)⟩,⟨10*(v 2:ℝ),10*(v 3:ℝ)⟩)
  map_zero' := by apply WithLp.ofLp_injective 2; ext <;> simp <;> rfl
  map_add' := by intro x y; apply WithLp.ofLp_injective 2; ext <;> simp [mul_add] <;> rfl

def periods : AddSubgroup E := shift.range
abbrev Torus := E ⧸ periods
def project (x : E) : Torus := x

theorem period_gap {z : E} (hz : z∈periods) (small : ‖z‖<10) : z=0 := by
  obtain ⟨v,rfl⟩ := hz
  have l := (WithLp.norm_fst_le (p:=2) ℂ (shift v)).trans_lt small
  have r := (WithLp.norm_snd_le (p:=2) ℂ (shift v)).trans_lt small
  have each (n : ℤ) (h : |10*(n:ℝ)|<10) : n=0 := by
    have a := (abs_lt.mp h).1; have b := (abs_lt.mp h).2
    have a' : (-1:ℝ)<n := by linarith
    have b' : (n:ℝ)<1 := by linarith
    have ai : (-1:ℤ)<n := by exact_mod_cast a'
    have bi : n<(1:ℤ) := by exact_mod_cast b'
    omega
  have first := (Complex.abs_re_le_norm _).trans_lt l
  have second := (Complex.abs_im_le_norm _).trans_lt l
  have third := (Complex.abs_re_le_norm _).trans_lt r
  have fourth := (Complex.abs_im_le_norm _).trans_lt r
  have e : v=0 := by
    funext i
    fin_cases i
    · exact each _ first
    · exact each _ second
    · exact each _ third
    · exact each _ fourth
  rw [e,map_zero]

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
end PinchedBalls

namespace PinchedBalls
open Set Filter Metric
open scoped ContDiff Topology

def segment (x y : E) (u : ℝ) := (1-u) • x + u • y
def inward (p : Pair) (a : ℝ) := (1-a) • site p.2

theorem inward_lt (p : Pair) {a : ℝ} (ap : 0<a) (a1 : a<1) :
    dist (point p.1) (inward p a)<1 := by
  rw [dist_eq_norm]
  have e := WithLp.prod_norm_sq_eq_of_L2 (point p.1-inward p a)
  change _ = ‖(3/5:ℝ) • direction p.1-(1-a) • (0:ℂ)‖^2+
    ‖(0:ℂ)-(1-a) • ((4/5:ℝ) • direction p.2)‖^2 at e
  simp [dir_norm] at e
  norm_num at e
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr a1)] at e
  nlinarith [mul_pos ap (sub_pos.mpr a1),sq_nonneg (‖point p.1-inward p a‖-1)]

theorem flat_inward {w : E → ℝ} (p : Pair)
    (flat : ∀ t∈Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 (chord p t), w x=1) :
    ∃ δ : ℝ,0<δ ∧ ∀ a∈Ioo (0:ℝ) δ, ∀ t∈Icc (0:ℝ) 1,w (segment (point p.1) (inward p a) t)=1 := by
  let S := chord p '' Icc (0:ℝ) 1
  have compact : IsCompact S := isCompact_Icc.image (chord_cont.comp (continuous_const.prodMk continuous_id))
  have inside : S⊆interior {x:E|w x=1} := by
    rintro z ⟨t,ht,rfl⟩; exact mem_interior_iff_mem_nhds.mpr (flat t ht)
  obtain ⟨r,rp,rb⟩ := compact.exists_thickening_subset_open isOpen_interior inside
  let d := r/(‖site p.2‖+1)
  have pos : 0<‖site p.2‖+1 := by positivity
  refine ⟨d,div_pos rp pos,?_⟩
  intro a ha t ht
  apply interior_subset (s:={x:E|w x=1})
  apply rb
  apply mem_thickening_iff.mpr
  refine ⟨chord p t,⟨t,ht,rfl⟩,?_⟩
  rw [dist_eq_norm]
  have e : segment (point p.1) (inward p a) t-chord p t=(-(t*a)) • site p.2 := by
    unfold segment inward chord; module
  rw [e,norm_smul,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg ht.1,abs_of_pos ha.1]
  have b := (lt_div_iff₀ pos).mp ha.2
  nlinarith [ha.1,mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha.1.le ht.2) (norm_nonneg (site p.2))]
end PinchedBalls

namespace PinchedBalls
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

theorem midpoint_identity (p : Pair) : mid p=midpoint ℝ (point p.1) (site p.2) := by
  simp [mid,chord,midpoint_eq_smul_add,sub_smul,smul_add]; module

/-- A positive speed-cost perturbation at a diameter midpoint gives a uniform strict
increase in travel lengths, also for endpoints in a neighborhood of the original pair. -/
theorem barrier {w : E → ℝ} (wc : Continuous w) (w1 : ∀ x,1≤w x) (p : Pair) (rise : 1<w (mid p)) :
    ∃ d : ℝ,0<d ∧ ∀ γ : ℝ → E, ContDiff ℝ 1 γ → dist (γ 0) (point p.1)≤d →
      dist (γ 1) (site p.2)≤d → 1+d≤travel w γ 0 1 := by
  let c := (w (mid p)-1)/2
  have cp : 0<c := by dsimp [c]; linarith
  obtain ⟨r,rp,rb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const wc).mem_nhds
    (show 1+c<w (mid p) by dsimp [c]; linarith))
  let h := min (1/16:ℝ) (r^2/200)
  have hp : 0<h := lt_min (by norm_num) (by positivity)
  have hs : h≤1/16 := min_le_left ..; have hq : h≤r^2/200 := min_le_right ..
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
  have low : 1-2*d≤acc γ 1 := by
    have a := dist_triangle4 (point p.1) (γ 0) (γ 1) (site p.2)
    rw [unit_cross p,dist_comm (point p.1) (γ 0)] at a
    linarith [base_bound hc (s:=0) (t:=1) (by norm_num)]
  rw [travel_split hc wc]
  by_contra! bad
  obtain ⟨s,hsI,es⟩ : 1/2-h∈acc γ '' Icc (0:ℝ) 1 :=
    intermediate_value_Icc zero_le_one (acc_cont hc).continuousOn (by rw [az]; constructor <;> linarith)
  obtain ⟨t,htI,et⟩ : 1/2+h∈acc γ '' Icc (0:ℝ) 1 :=
    intermediate_value_Icc zero_le_one (acc_cont hc).continuousOn (by rw [az]; constructor <;> linarith)
  have st : s≤t := by
    by_contra! z
    have := mono z.le; linarith
  have loc (u : ℝ) (hu : u∈Icc s t) : 1+c≤w (γ u) := by
    apply le_of_lt; apply rb
    have A := mono hu.1; have B := mono hu.2
    have dp1 := dist_triangle (γ u) (γ 0) (point p.1)
    rw [dist_comm (γ u) (γ 0)] at dp1
    have lo := base_bound hc (hsI.1.trans hu.1)
    have dq1 := dist_triangle (γ u) (γ 1) (site p.2)
    have hi := base_bound hc (hu.2.trans htI.2)
    have up : dist (γ u) (point p.1)≤1/2+3*h := by linarith
    have uq : dist (γ u) (site p.2)≤1/2+3*h := by linarith
    have sq := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (γ u) (point p.1) (site p.2)
    rw [unit_cross,←midpoint_identity] at sq
    have p2 := pow_le_pow_left₀ dist_nonneg up 2; have q2 := pow_le_pow_left₀ dist_nonneg uq 2
    change dist (γ u) (mid p)<r
    by_contra! no
    have r2 := pow_le_pow_left₀ rp.le no 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hp.le]
  have gain := excess_diff hc wc st loc
  rw [es,et] at gain
  have g₁ := gm hsI.1; have g₂ := gm htI.2
  nlinarith

end PinchedBalls

namespace PinchedBalls
open Set Filter Metric MeasureTheory intervalIntegral
open scoped ContDiff Topology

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

def excluded : Set (ℕ×ℕ) := {p | p.1∉(Encodable.decode (α:=Finset ℕ) p.2).getD ∅}

theorem point_norm (i : Index) : ‖point i‖≤1 := by
  have e := WithLp.prod_norm_sq_eq_of_L2 (point i)
  change _ = ‖(3/5:ℝ) • direction i‖^2 + ‖(0:ℂ)‖^2 at e
  simp [dir_norm] at e; norm_num at e; nlinarith [sq_nonneg (‖point i‖-1)]
theorem site_norm (j : Index) : ‖site j‖≤1 := by
  have e := WithLp.prod_norm_sq_eq_of_L2 (site j)
  change _ = ‖(0:ℂ)‖^2 + ‖(4/5:ℝ) • direction j‖^2 at e
  simp [dir_norm] at e; norm_num at e; nlinarith [sq_nonneg (‖site j‖-1)]

theorem strict_chord_coding {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z)
    (rise : ∀ p∈excluded,1<w (mid (tag p)))
    (flat : ∀ p∉excluded,∀ t∈Icc (0:ℝ) 1,∀ᶠ x in 𝓝 (chord (tag p) t),w x=1) :
    ∀ n (S : Finset (Fin n)),∃ y : E,‖y‖≤1 ∧ ∀ i : Fin n,
      (i∈S → lengthDist w (point (i.val:Index)) y<1) ∧
      (i∉S → 1<lengthDist w (point (i.val:Index)) y) := by
  classical
  intro n S
  let j := Encodable.encode (S.map Fin.valEmbedding)
  let y (a : ℝ) := (1-a) • site (j:Index)
  have code (i : Fin n) : (i.val,j)∈excluded ↔ i∉S := by
    simp [excluded,j,Fin.val_inj]
  have one (i : Fin n) : ∀ᶠ a in 𝓝[>] (0:ℝ),
      (i∈S → lengthDist w (point (i.val:Index)) (y a)<1) ∧
      (i∉S → 1<lengthDist w (point (i.val:Index)) (y a)) := by
    let p := tag (i.val,j)
    by_cases hi : i∈S
    · have hne : (i.val,j)∉excluded := fun z => (code i).mp z hi
      obtain ⟨δ,dp,b⟩ := flat_inward p (flat _ hne)
      filter_upwards [self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds dp)),
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)))] with a ha had ha1
      refine ⟨fun _ => (seg_cost (fun x => zero_le_one.trans (w1 x)) _ _ (b a ⟨ha,had⟩)).trans_lt (inward_lt p ha ha1),fun e => (e hi).elim⟩
    · obtain ⟨d,dp,b⟩ := barrier wc w1 p (rise _ ((code i).mpr hi))
      have yc : Continuous y := (continuous_const.sub continuous_id).smul continuous_const
      have eq0 : y 0=site (j:Index) := by simp [y]
      have ne : ∀ᶠ a in 𝓝 (0:ℝ),dist (y a) (site (j:Index))<d :=
        (isOpen_lt (yc.dist continuous_const) continuous_const).mem_nhds (by simpa [eq0] using dp)
      filter_upwards [ne.filter_mono nhdsWithin_le_nhds] with a ha
      refine ⟨fun h => (hi h).elim,fun _ => lt_of_lt_of_le (show 1<1+d by linarith) (le_csInf (costs_ne _ _ _) ?_)⟩
      rintro l ⟨γ,hc,h0,h1,rfl⟩
      apply b γ hc
      · rw [h0]; exact (dist_self _).le.trans dp.le
      · rw [h1]; exact ha.le
  have range : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<a ∧ a<1 :=
    (show ∀ᶠ a in 𝓝[>] (0:ℝ),0<a from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨a,ha,hR⟩ := ((Filter.eventually_all.mpr one).and range).exists
  refine ⟨y a,?_,ha⟩
  rw [show y a=(1-a) • site (j:Index) from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hR.2])]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hR.1])).trans (site_norm _)

theorem euclidean_strict_units (k : ℕ) {η : ℝ} (pos : 0<η) :
    ∃ f : E → ℝ,ContDiff ℝ ∞ f ∧ SmallTensor f k η ∧ tsupport f⊆closedBall 0 2 ∧ (∀ x,0≤f x) ∧
    ∀ n (S : Finset (Fin n)),∃ y : E,‖y‖≤1 ∧ ∀ i : Fin n,
      (i∈S → lengthDist (weight f) (point (i.val:Index)) y<1) ∧
      (i∉S → 1<lengthDist (weight f) (point (i.val:Index)) y) := by
  obtain ⟨f,sm,small,hk,nonneg,rise,flat⟩ := smooth_chord_coding excluded k pos
  refine ⟨f,sm,small,hk,nonneg,strict_chord_coding (Real.continuous_sqrt.comp (continuous_const.add sm.continuous)) ?_ ?_ ?_⟩
  · intro x; exact Real.one_le_sqrt.mpr (by linarith [nonneg x])
  · intro p h; exact lt_of_not_ge (fun le => (not_lt_of_ge (Real.sqrt_le_one.mp le)) (by linarith [rise p h]))
  · intro p h t ht; filter_upwards [flat p h t ht] with x hx; simp [weight,hx]
end PinchedBalls

namespace PinchedBalls
open Set Metric Filter MeasureTheory intervalIntegral
open scoped ContDiff Topology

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
    (gap : 1<lengthDist w x y) : 1<torusDist w (project x) (project y) := by
  let b := min (lengthDist w x y) 2
  have bp : 1<b := lt_min gap (by norm_num)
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

theorem norm_chord (p : Pair) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ‖chord p t‖≤1 := by
  unfold chord
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  nlinarith [mul_le_mul_of_nonneg_left (point_norm p.1) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (site_norm p.2) ht.1]

/-- On ℝ⁴/(10ℤ)⁴ the conformal tensor (1+f)g_flat can be smooth and arbitrarily
Cᵏ-close to flat while its open and closed unit balls realize every finite labelling,
with strict inequalities in both cases. -/
theorem flat_torus_strict_units (k : ℕ) {η : ℝ} (positive : 0<η) :
    ∃ f : E → ℝ,ContDiff ℝ ∞ f ∧ SmallTensor f k η ∧ (∀ z∈periods,∀ x,f (x+z)=f x) ∧
      (∀ x,0≤f x) ∧ ∀ n (S : Finset (Fin n)),∃ y : Torus,∀ i : Fin n,
      (i∈S → torusDist (weight f) (project (point (i.val:Index))) y<1) ∧
      (i∉S → 1<torusDist (weight f) (project (point (i.val:Index))) y) := by
  obtain ⟨f,sm,small,hk,nonneg,rise,flat⟩ := smooth_chord_coding excluded k positive
  let F := tiled f
  have cont := tiled_smooth sm hk
  have w1 (z : E) : 1≤weight F z := Real.one_le_sqrt.mpr (by linarith [tiled_nonneg nonneg z])
  have wc : Continuous (weight F) := Real.continuous_sqrt.comp (continuous_const.add cont.continuous)
  have per (z : E) (hz : z∈periods) (x : E) : weight F (x+z)=weight F x := by
    simp only [weight,F,tiled_shift f hz]
  have localEq {x : E} (hx : ‖x‖<4) : F x=f x := by
    simpa using tiled_near f periods.zero_mem (show dist x 0<4 by simpa using hx)
  have rise' (p) (h : p∈excluded) : 1<weight F (mid (tag p)) := by
    unfold weight; rw [localEq ((norm_mid _).trans (by norm_num))]
    exact lt_of_not_ge (fun le => (not_lt_of_ge (Real.sqrt_le_one.mp le)) (by linarith [rise p h]))
  have flat' (p) (h : p∉excluded) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ∀ᶠ x in 𝓝 (chord (tag p) t),weight F x=1 := by
    have hr : ‖chord (tag p) t‖<4 := (norm_chord _ ht).trans_lt (by norm_num)
    filter_upwards [flat p h t ht,(isOpen_lt continuous_norm continuous_const).mem_nhds hr] with x hz hx
    simp [weight,localEq hx,hz]
  refine ⟨F,cont,tiled_small small hk,fun z hz x => tiled_shift f hz x,tiled_nonneg nonneg,?_⟩
  intro n S
  obtain ⟨y,hy,lab⟩ := strict_chord_coding wc w1 rise' flat' n S
  exact ⟨project y,fun i => ⟨fun hi => (torus_le_cover w1 _ _).trans_lt ((lab i).1 hi),
    fun hi => no_winding_shortcut wc w1 per (point_norm _) hy ((lab i).2 hi)⟩⟩
/-- Uniform probability and empirical mass, evaluated by counting finite indices. -/
def frequency {n : ℕ} (P : Fin n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card:ℝ)/n

/-- A single smooth metric works at every sample size. For every sample, including repeated
draws, the same unit center misses all observed probes and captures at least half their law. -/
theorem torus_sampling (k : ℕ) {η : ℝ} (positive : 0<η) :
    ∃ f : E → ℝ,ContDiff ℝ ∞ f ∧ SmallTensor f k η ∧ (∀ z∈periods,∀ x,f (x+z)=f x) ∧
    (∀ x,0≤f x) ∧ ∀ n : ℕ,0<n → ∀ s : Fin n → Fin (2*n),∃ y : Torus,
      let d := fun i : Fin (2*n) => torusDist (weight f) (project (point (i.val:Index))) y
      1/2≤frequency (fun i => d i<1) ∧ frequency (fun j => d (s j)≤1)=0 := by
  classical
  obtain ⟨f,sm,small,per,nonneg,shatter⟩ := flat_torus_strict_units k positive
  refine ⟨f,sm,small,per,nonneg,?_⟩
  intro n hn s
  let seen := Finset.univ.image s
  obtain ⟨y,hy⟩ := shatter (2*n) seenᶜ
  let d := fun i : Fin (2*n) => torusDist (weight f) (project (point (i.val:Index))) y
  refine ⟨y,?_⟩
  change 1/2≤frequency (fun i => d i<1) ∧ frequency (fun j => d (s j)≤1)=0
  have inside (i : Fin (2*n)) : d i<1 ↔ i∈seenᶜ :=
    ⟨fun h => by by_contra ne; exact (not_lt_of_ge ((hy i).2 ne).le) h,(hy i).1⟩
  have outside (j : Fin n) : ¬d (s j)≤1 :=
    not_le_of_gt ((hy (s j)).2 (by simp [seen]))
  constructor
  · have e : Finset.univ.filter (fun i => d i<1)=seenᶜ := by ext i; simp [inside]
    have size : seen.card≤n := by simpa [seen] using Finset.card_image_le (s:=Finset.univ) (f:=s)
    have hnat : n≤seenᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
    have hreal : (n:ℝ)≤(seenᶜ.card:ℝ) := by exact_mod_cast hnat
    unfold frequency; rw [e,le_div_iff₀ (by exact_mod_cast (show 0<2*n by omega))]
    push_cast; linarith
  · simp [frequency,outside]
end PinchedBalls
