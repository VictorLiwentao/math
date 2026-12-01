module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Logic.Equiv.Finset

@[expose] public section
noncomputable section
namespace ComparisonH2
open Real
open scoped RealInnerProductSpace
open Set Metric Filter
open scoped Topology
abbrev E := ℂ
def time (x : E) := sqrt (1+‖x‖^2)
def lorentz (x y : E) := time x*time y-⟪x,y⟫
def hd (x y : E) := arcosh (lorentz x y)

theorem time_pos (x : E) : 0<time x := sqrt_pos.mpr (by positivity)
theorem time_sq (x : E) : time x^2=1+‖x‖^2 := sq_sqrt (by positivity)
theorem lor_symmetric (x y : E) : lorentz x y=lorentz y x := by
  rw [lorentz,lorentz,real_inner_comm x y,mul_comm (time x)]
theorem lor_ge (x y : E) : 1≤lorentz x y := by
  have h : 1+‖x‖*‖y‖ ≤ time x*time y := by
    apply (sq_le_sq₀ (by positivity) (mul_pos (time_pos _) (time_pos _)).le).mp
    rw [mul_pow,time_sq,time_sq]
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  unfold lorentz
  linarith [real_inner_le_norm x y]

def boost (p x : E) := x+(⟪p,x⟫/(time p+1)-time x) • p

theorem boost_pair (p x y : E) :
    ⟪boost p x,boost p y⟫=⟪x,y⟫+lorentz p x*lorentz p y-time x*time y := by
  simp only [boost,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have e : ‖p‖^2=(time p+1)*(time p-1) := by nlinarith [time_sq p]
  rw [e]; unfold lorentz; rw [real_inner_comm x p]
  field_simp [show time p+1≠0 by linarith [time_pos p]]
  ring
theorem time_boost (p x : E) : time (boost p x)=lorentz p x := by
  apply (sq_eq_sq₀ (time_pos _).le ((by norm_num : (0:ℝ)≤1).trans (lor_ge _ _))).mp
  have e := boost_pair p x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  rw [time_sq]; nlinarith [time_sq x]
theorem boost_lorentz (p x y : E) : lorentz (boost p x) (boost p y)=lorentz x y := by
  unfold lorentz; rw [time_boost,time_boost,boost_pair]; ring
theorem cosh_hd (x y : E) : cosh (hd x y)=lorentz x y := cosh_arcosh (lor_ge x y)
theorem sinh_hd (x y : E) : sinh (hd x y)=‖boost x y‖ := by
  apply (sq_eq_sq₀ (sinh_nonneg_iff.mpr (arcosh_nonneg (lor_ge x y))) (norm_nonneg _)).mp
  have e := cosh_sq_sub_sinh_sq (hd x y)
  rw [cosh_hd,←time_boost,time_sq] at e; change sinh (hd x y)^2=‖boost x y‖^2; linarith
theorem hd_triangle (x y z : E) : hd x z≤hd x y+hd y z := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm (boost y x) (boost y z))
  have e := boost_lorentz y x z
  unfold lorentz at e
  rw [time_boost,time_boost] at e
  have lo : 0≤hd x z := arcosh_nonneg (lor_ge x z)
  have hi : 0≤hd x y+hd y z := add_nonneg (arcosh_nonneg (lor_ge x y)) (arcosh_nonneg (lor_ge y z))
  apply (show cosh (hd x z)≤cosh (hd x y+hd y z) ↔ _ by rw [cosh_le_cosh,abs_of_nonneg lo,abs_of_nonneg hi]).mp
  rw [cosh_hd,cosh_add,cosh_hd,cosh_hd,show hd x y=hd y x by rw [hd,hd,lor_symmetric],sinh_hd,sinh_hd]
  rw [lor_symmetric x y]
  change time x*time z-⟪x,z⟫≤_; linarith


theorem time_neg (p : E) : time (-p)=time p := by simp [time]
theorem hd_symm (p q : E) : hd p q=hd q p := by rw [hd,hd,lor_symmetric]
theorem hd_nonneg (p q : E) : 0≤hd p q := arcosh_nonneg (lor_ge _ _)
theorem hd_self (p : E) : hd p p=0 := by
  unfold hd lorentz; rw [real_inner_self_eq_norm_sq,←sq,time_sq]; simp
theorem time_zero : time (0:E)=1 := by simp [time]
theorem boost_zero (p : E) : boost p 0 = -p := by simp [boost,time_zero]
theorem boost_self (p : E) : boost p p=0 := by
  unfold boost; rw [real_inner_self_eq_norm_sq]
  have e : ‖p‖^2/(time p+1)-time p=(-1:ℝ) := by
    field_simp [show time p+1≠0 by linarith [time_pos p]]; nlinarith [time_sq p]
  rw [e]; simp

theorem boost_inverse (p x : E) : boost (-p) (boost p x)=x := by
  conv_lhs => rw [boost]
  rw [time_boost,time_neg,inner_neg_left,smul_neg]
  simp only [boost,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have e : (⟪p,x⟫/(time p+1)-time x)-
      (-(⟪p,x⟫+(⟪p,x⟫/(time p+1)-time x)*‖p‖^2)/(time p+1)-lorentz p x)=0 := by
    have eq : ‖p‖^2=(time p+1)*(time p-1) := by nlinarith [time_sq p]
    rw [eq]; unfold lorentz
    field_simp [show time p+1≠0 by linarith [time_pos p]]; ring
  rw [show ∀ (A B : ℝ),x+A • p + -(B • p)=x+(A-B) • p by intros; module,e,zero_smul,add_zero]

theorem time_cont : Continuous time := by unfold time; fun_prop
theorem boost_cont (p : E) : Continuous (boost p) := by
  unfold boost
  have hc := time_cont
  fun_prop
theorem hd_cont (p : E) : Continuous (hd p) := by
  apply Real.continuousOn_arcosh.comp_continuous (s:=Set.Ici 1) _ (fun x => lor_ge p x)
  unfold lorentz
  have hc := time_cont
  fun_prop

def ray (v : E) (t : ℝ) := sinh t • v
theorem time_ray {v : E} (unitv : ‖v‖=1) (t : ℝ) : time (ray v t)=cosh t := by
  apply (sq_eq_sq₀ (time_pos _).le (cosh_pos _).le).mp
  rw [time_sq,ray,norm_smul,Real.norm_eq_abs,unitv,mul_one,sq_abs,cosh_sq']
theorem hd_ray {v : E} (unitv : ‖v‖=1) (s t : ℝ) : hd (ray v s) (ray v t)=|s-t| := by
  unfold hd lorentz
  rw [time_ray unitv,time_ray unitv]
  simp only [ray,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,unitv,one_pow,mul_one]
  rw [mul_comm (sinh t),←cosh_sub,←cosh_abs (s-t),arcosh_cosh (abs_nonneg _)]
theorem hd_boost (p x y : E) : hd (boost p x) (boost p y)=hd x y := by simp [hd,boost_lorentz]
def tangent (p q : E) := (sinh (hd p q))⁻¹ • boost p q
def geodesic (p q : E) (t : ℝ) := boost (-p) (ray (tangent p q) t)
theorem tan_unit {p q : E} (h : 0<hd p q) : ‖tangent p q‖=1 := by
  rw [tangent,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sinh_pos_iff.mpr h)),←sinh_hd]
  exact inv_mul_cancel₀ (sinh_pos_iff.mpr h).ne'
theorem geo_dist {p q : E} (h : 0<hd p q) (s t : ℝ) : hd (geodesic p q s) (geodesic p q t)=|s-t| := by
  rw [geodesic,geodesic,hd_boost,hd_ray (tan_unit h)]
theorem geo_zero (p q : E) : geodesic p q 0=p := by simp [geodesic,ray,boost_zero]
theorem geo_end {p q : E} (h : 0<hd p q) : geodesic p q (hd p q)=q := by
  rw [geodesic,ray,tangent,smul_smul,mul_inv_cancel₀ (sinh_pos_iff.mpr h).ne',one_smul,boost_inverse]
theorem geo_cont (p q : E) : Continuous (geodesic p q) :=
  (boost_cont _).comp (Real.continuous_sinh.smul continuous_const)



end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric
open scoped Topology RealInnerProductSpace
theorem hd_zero_iff (p q : E) : hd p q=0 ↔ p=q := by
  refine ⟨fun h => ?_,fun e => e ▸ hd_self q⟩
  have z := sinh_hd p q
  rw [h,sinh_zero] at z
  have v := boost_inverse p q
  rw [norm_eq_zero.mp z.symm,boost_zero,neg_neg] at v
  exact v

structure Admissible (p q : E) (T : ℝ) (γ : ℝ → E) : Prop where
  nonneg : 0≤T
  continuous : Continuous γ
  start_eq : γ 0=p
  finish_eq : γ T=q
  speed_le_one : ∀ s∈Icc (0:ℝ) T,∀ t∈Icc (0:ℝ) T,s≤t → hd (γ s) (γ t)≤t-s
def energy (w : E → ℝ) (γ : ℝ → E) (T : ℝ) := ∫ t in (0:ℝ)..T,w (γ t)
def lengths (w : E → ℝ) (p q : E) : Set ℝ :=
  {l | ∃ T γ, Admissible p q T γ ∧ energy w γ T=l}
def deformed (w : E → ℝ) (p q : E) := sInf (lengths w p q)

theorem baseline {T : ℝ} {p q : E} {γ : ℝ → E} (a : Admissible p q T γ) : hd p q≤T := by
  have h := a.speed_le_one 0 ⟨le_rfl,a.nonneg⟩ T ⟨a.nonneg,le_rfl⟩ a.nonneg
  simpa only [a.start_eq,a.finish_eq,sub_zero] using h

theorem geo_adm {p q : E} (h : 0<hd p q) : Admissible p q (hd p q) (geodesic p q) := by
  refine ⟨h.le,geo_cont _ _,geo_zero _ _,geo_end h,?_⟩
  intro s hs t ht st; rw [geo_dist h,abs_of_nonpos (sub_nonpos.mpr st)]; linarith
theorem lengths_ne (w : E → ℝ) (p q : E) : (lengths w p q).Nonempty := by
  rcases (hd_nonneg p q).eq_or_lt with z|h
  · obtain rfl := (hd_zero_iff p q).mp z.symm
    exact ⟨_,0,fun _ => p,⟨le_rfl,continuous_const,rfl,rfl,fun s _ t _ st => by rw [hd_self]; linarith⟩,rfl⟩
  · exact ⟨_,_,_,geo_adm h,rfl⟩
theorem lower_integral {f : ℝ → ℝ} (fc : Continuous f) {a b c : ℝ} (h : a≤b)
    (lo : ∀ t∈Icc a b,c≤f t) : (b-a)*c≤∫ t in a..b,f t := by
  have e := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) h (continuous_const.intervalIntegrable ..) (fc.intervalIntegrable ..) lo
  simpa [intervalIntegral.integral_const] using e

theorem flat_geodesic {w : E → ℝ} (wc : Continuous w) (w1 : ∀ x,1≤w x) {p q : E} (pos : 0<hd p q)
    (flat : ∀ t∈Icc (0:ℝ) (hd p q),w (geodesic p q t)=1) :
    deformed w p q≤hd p q := by
  apply csInf_le (s:=lengths w p q)
  · refine ⟨0,?_⟩
    rintro _ ⟨T,γ,a,rfl⟩
    have l := lower_integral (wc.comp a.continuous) a.nonneg (fun t _ => w1 (γ t))
    change 0≤∫ t in (0:ℝ)..T,w (γ t)
    exact a.nonneg.trans (by simpa using l)
  · refine ⟨hd p q,geodesic p q,geo_adm pos,?_⟩
    unfold energy
    calc
      _ = ∫ _ in (0:ℝ)..hd p q,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact flat t (by simpa [Set.uIcc_of_le pos.le] using ht)
      _ = _ := by simp

end ComparisonH2

namespace ComparisonH2
open Real Set Metric Filter MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Topology

theorem hd_le_deformed {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) (p q) :
    hd p q≤deformed w p q := by
  apply le_csInf (lengths_ne ..)
  rintro _ ⟨T,γ,adm,rfl⟩
  apply (baseline adm).trans
  simpa [energy] using lower_integral (wc.comp adm.continuous) adm.nonneg (fun t _ => w1 (γ t))
theorem bounds {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) (p q) : BddBelow (lengths w p q) := by
  refine ⟨hd p q,?_⟩
  rintro _ ⟨T,γ,adm,rfl⟩
  apply (baseline adm).trans
  simpa [energy] using lower_integral (wc.comp adm.continuous) adm.nonneg (fun t _ => w1 (γ t))
theorem deformed_le {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) {C : ℝ}
    (wC : ∀ z,w z≤C) (p q : E) : deformed w p q≤C*hd p q := by
  by_cases eq : p=q
  · subst q
    rw [hd_self,mul_zero]
    apply csInf_le (bounds wc w1 p p)
    exact ⟨0,fun _ => p,⟨le_rfl,continuous_const,rfl,rfl,fun s _ t _ st => by rw [hd_self]; linarith⟩,by simp [energy]⟩
  · have pos := (hd_nonneg p q).lt_of_ne (fun z => eq ((hd_zero_iff _ _).mp z.symm))
    have A := csInf_le (bounds wc w1 p q)
      (show energy w (geodesic p q) (hd p q)∈lengths w p q from ⟨_,_,geo_adm pos,rfl⟩)
    apply A.trans
    have cmp := intervalIntegral.integral_mono_on (μ:=volume) pos.le ((wc.comp (geo_cont p q)).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun t _ => wC (geodesic p q t))
    simpa [energy,mul_comm] using cmp

def splice (T : ℝ) (γ δ : ℝ → E) (t : ℝ) := if t≤T then γ t else δ (t-T)
theorem splice_right (T : ℝ) {γ δ : ℝ → E} (matchAt : γ T=δ 0) {t : ℝ} (h : T≤t) :
    splice T γ δ t=δ (t-T) := by rcases h.eq_or_lt with rfl|h; simp [splice,matchAt]; simp [splice,not_le.mpr h]
theorem splice_adm {p q r T U γ δ} (g : Admissible p q T γ) (e : Admissible q r U δ) :
    Admissible p r (T+U) (splice T γ δ) := by
  have m := g.finish_eq.trans e.start_eq.symm
  refine ⟨add_nonneg g.nonneg e.nonneg,Continuous.if_le g.continuous
    (e.continuous.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    (fun t ht => by simpa [show t=T from ht] using m),by simp [splice,g.nonneg,g.start_eq],?_,?_⟩
  · rw [splice_right T m (by linarith [e.nonneg])]; simpa using e.finish_eq
  · intro s hs t ht st
    by_cases a : t≤T
    · have b := st.trans a
      simpa [splice,a,b] using g.speed_le_one s ⟨hs.1,b⟩ t ⟨ht.1,a⟩ st
    · have tR : t-T∈Icc (0:ℝ) U := ⟨by linarith,by linarith [ht.2]⟩
      rw [splice_right _ m (le_of_not_ge a)]
      by_cases b : s≤T
      · rw [splice,if_pos b]
        have triangle := hd_triangle (γ s) q (δ (t-T))
        have lo := g.speed_le_one s ⟨hs.1,b⟩ T ⟨g.nonneg,le_rfl⟩ b
        have hi := e.speed_le_one 0 ⟨le_rfl,e.nonneg⟩ (t-T) tR tR.1
        rw [g.finish_eq] at lo; rw [e.start_eq,sub_zero] at hi; linarith
      · rw [splice_right _ m (le_of_not_ge b)]
        have bR : s-T∈Icc (0:ℝ) U := ⟨by linarith,by linarith [hs.2]⟩
        simpa using e.speed_le_one (s-T) bR (t-T) tR (sub_le_sub_right st T)

theorem splice_energy {p q r T U γ δ} {w : E → ℝ} (wc : Continuous w)
    (g : Admissible p q T γ) (e : Admissible q r U δ) :
    energy w (splice T γ δ) (T+U)=energy w γ T+energy w δ U := by
  have c : Continuous (fun t => w (splice T γ δ t)) := wc.comp (splice_adm g e).continuous
  unfold energy
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 T) (c.intervalIntegrable T (T+U))]
  congr 1
  · apply integral_congr; intro t ht
    change w (splice T γ δ t)=w (γ t)
    rw [splice,if_pos ((uIcc_of_le g.nonneg ▸ ht).2)]
  · calc
      _ = ∫ t in T..T+U,w (δ (t-T)) := by
        apply integral_congr; intro t ht
        change w (splice T γ δ t)=w (δ (t-T))
        rw [splice_right _ (g.finish_eq.trans e.start_eq.symm) ((uIcc_of_le (by linarith [e.nonneg] : T≤T+U) ▸ ht).1)]
      _ = _ := by simpa using intervalIntegral.integral_comp_sub_right (a:=T) (b:=T+U) (fun t => w (δ t)) T

theorem deformed_triangle {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) (p q r : E) :
    deformed w p r≤deformed w p q+deformed w q r := by
  by_contra! h
  let ε := (deformed w p r-(deformed w p q+deformed w q r))/3
  have ep : 0<ε := by dsimp [ε]; linarith
  obtain ⟨a,⟨T,γ,adm,A⟩,ha⟩ := exists_lt_of_csInf_lt (lengths_ne w p q)
    (show deformed w p q<deformed w p q+ε by linarith)
  obtain ⟨b,⟨U,δ,adm',B⟩,hb⟩ := exists_lt_of_csInf_lt (lengths_ne w q r)
    (show deformed w q r<deformed w q r+ε by linarith)
  have le := csInf_le (bounds wc w1 p r) (show a+b∈lengths w p r from
    ⟨_,_,splice_adm adm adm',by rw [splice_energy wc adm adm',A,B]⟩)
  change deformed w p r≤a+b at le
  dsimp [ε] at *; linarith

theorem deformed_symm {w : E → ℝ} (p q : E) : deformed w p q=deformed w q p := by
  have inc (x y : E) : lengths w x y⊆lengths w y x := by
    rintro _ ⟨T,γ,a,rfl⟩
    refine ⟨T,fun t => γ (T-t),⟨a.nonneg,a.continuous.comp (continuous_const.sub continuous_id),
      by simpa using a.finish_eq,by simpa using a.start_eq,?_⟩,?_⟩
    · intro s hs t ht st; rw [hd_symm]
      have b := a.speed_le_one (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ (T-s)
        ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ (sub_le_sub_left st _)
      linarith
    · simpa [energy] using intervalIntegral.integral_comp_sub_left (a:=0) (b:=T) (fun t => w (γ t)) T
  exact congrArg sInf (Subset.antisymm (inc p q) (inc q p))

/-- Metric completeness in its sequential form; every Cauchy sequence has a limit
for the very same deformed length distance. -/
theorem deformed_complete {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z)
    {C : ℝ} (wC : ∀ z,w z≤C) {u : ℕ → E}
    (cauchy : ∀ ε : ℝ,0<ε → ∃ N,∀ m≥N,∀ n≥N,deformed w (u m) (u n)<ε) :
    ∃ y : E,∀ ε : ℝ,0<ε → ∃ N,∀ n≥N,deformed w (u n) y<ε := by
  obtain ⟨N,hN⟩ := cauchy 1 zero_lt_one
  let v (n : ℕ) := u (N+n)
  let F := boost (-(u N)) '' closedBall (0:E) (sinh 1)
  have K : IsCompact F := (isCompact_closedBall _ _).image (boost_cont _)
  have vF (n : ℕ) : v n∈F := by
    refine ⟨boost (u N) (v n),?_,boost_inverse ..⟩
    rw [Metric.mem_closedBall,dist_zero_right,←sinh_hd,sinh_le_sinh]
    exact ((hd_le_deformed wc w1 _ _).trans_lt (hN _ le_rfl _ (Nat.le_add_right ..))).le
  obtain ⟨y,_,φ,mono,tend⟩ := K.tendsto_subseq vF
  refine ⟨y,?_⟩
  intro ε positive
  obtain ⟨n0,hs⟩ := cauchy (ε/2) (by positivity)
  have hdlim := (hd_cont y).continuousAt.tendsto.comp tend
  have cont := (show Continuous (fun z : E => C*hd y z) from continuous_const.mul (hd_cont y)).continuousAt.tendsto.comp tend
  have small : ∀ᶠ j in atTop,C*hd y (v (φ j))<ε/2 := cont.eventually (Iio_mem_nhds (by simp [hd_self]; positivity))
  obtain ⟨j,hj,large⟩ := (small.and (eventually_ge_atTop n0)).exists
  refine ⟨n0,fun n hn => ?_⟩
  have first := hs n hn (N+φ j) (by have jj : j≤φ j := mono.id_le j; exact large.trans (jj.trans (Nat.le_add_left ..)))
  have second := deformed_le wc w1 wC (v (φ j)) y
  rw [hd_symm] at second
  have full := deformed_triangle wc w1 (u n) (v (φ j)) y
  change deformed w (u n) (v (φ j))<ε/2 at first
  linarith
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

def baseDen (x : E) := 1+⟪x,x⟫
theorem den_pos (x : E) : 0<baseDen x := by unfold baseDen; linarith [(show 0≤⟪x,x⟫ from real_inner_self_nonneg)]
def g (x u v : E) := ⟪u,v⟫-⟪x,u⟫*⟪x,v⟫/baseDen x
theorem g_comm (x u v : E) : g x u v=g x v u := by unfold g; rw [real_inner_comm u v]; ring
theorem g_smul (x u v : E) (a : ℝ) : g x (a • u) v=a*g x u v := by
  unfold g; rw [real_inner_smul_left,real_inner_smul_right]; ring
theorem g_add (x u v w : E) : g x (u+v) w=g x u w+g x v w := by
  unfold g; rw [inner_add_left,inner_add_right]; ring
theorem g_x (x v : E) : g x x v=⟪x,v⟫/baseDen x := by
  unfold g; field_simp [(den_pos x).ne']; unfold baseDen; ring
theorem g_ge (x v : E) : ‖v‖^2/baseDen x≤g x v v := by
  unfold g
  rw [real_inner_self_eq_norm_sq,le_sub_iff_add_le,←add_div,div_le_iff₀ (den_pos x)]
  unfold baseDen; rw [real_inner_self_eq_norm_sq]
  have b := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg v)) |>.mpr (abs_real_inner_le_norm x v)
  rw [sq_abs,mul_pow] at b
  nlinarith

def flatGrad (f : E → ℝ) (x : E) := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
def grad (f : E → ℝ) (x : E) := flatGrad f x+⟪x,flatGrad f x⟫ • x
theorem grad_correct (f : E → ℝ) (x v : E) : g x (grad f x) v=fderiv ℝ f x v := by
  rw [grad,g_add,g_smul,g_x,g,flatGrad,InnerProductSpace.toDual_symm_apply]
  ring

def metricTensor (f : E → ℝ) (e : ℝ) (x u v : E) := exp (2*e*f x)*g x u v
def Γbase (x u v : E) := (-g x u v) • x
def Γ (f : E → ℝ) (e : ℝ) (x u v : E) :=
  Γbase x u v + e • ((fderiv ℝ f x u) • v + (fderiv ℝ f x v) • u - (g x u v) • grad f x)
theorem gamma_symmetric (f : E → ℝ) (e : ℝ) (x u v : E) : Γ f e x u v=Γ f e x v u := by
  unfold Γ Γbase; rw [g_comm x u v]; abel
theorem gamma0 (f : E → ℝ) (x u v : E) : Γ f 0 x u v=Γbase x u v := by simp [Γ]
def line (x a : E) (t : ℝ) := x+t • a
theorem line_deriv (x a : E) : HasDerivAt (line x a) a 0 := by
  have d := ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  change HasDerivAt (line x a) ((1:ℝ) • a) 0 at d
  simpa only [one_smul] using d
theorem line_zero (x a : E) : line x a 0=x := by simp [line]
theorem inner_line (x a v : E) : HasDerivAt (fun t => ⟪line x a t,v⟫) ⟪a,v⟫ 0 := by
  simpa using (line_deriv x a).inner ℝ (hasDerivAt_const (0:ℝ) v)
theorem den_deriv (x a : E) : HasDerivAt (fun t => baseDen (line x a t)) (2*⟪x,a⟫) 0 := by
  have d := ((line_deriv x a).inner ℝ (line_deriv x a)).const_add 1
  simpa [baseDen,line_zero,real_inner_comm a x,two_mul] using d

theorem g_deriv (x a u v : E) : HasDerivAt (fun t => g (line x a t) u v)
    (g x (Γbase x a u) v+g x u (Γbase x a v)) 0 := by
  have d := (((inner_line x a u).mul (inner_line x a v)).div (den_deriv x a) (by simpa [line_zero] using (den_pos x).ne')).const_sub ⟪u,v⟫
  simp only [line_zero] at d
  convert d using 1 <;> first | rfl | skip
  simp only [Γbase]
  rw [g_comm x u (_ • x),g_smul,g_smul,g_x,g_x]
  simp only [Pi.mul_apply,line_zero]
  unfold g; field_simp [(den_pos x).ne']; ring

theorem metric_compatible {f : E → ℝ} (sm : ContDiff ℝ ∞ f) (e : ℝ) (x a u v : E) :
    HasDerivAt (fun t => metricTensor f e (line x a t) u v)
      (metricTensor f e x (Γ f e x a u) v+metricTensor f e x u (Γ f e x a v)) 0 := by
  have d := ((sm.differentiable (by simp) (line x a 0)).hasFDerivAt).comp_hasDerivAt 0 (line_deriv x a)
  have d' := ((d.const_mul (2*e)).exp.mul (g_deriv x a u v))
  simp only [line_zero,Function.comp_apply] at d'
  convert d' using 1 <;> first | rfl | skip
  unfold metricTensor Γ
  rw [g_comm x u (_+_)]
  simp only [g_add,g_smul,sub_eq_add_neg,show ∀ z b c:E,g z (-b) c= -g z b c by intro z b c; simpa using g_smul z b c (-1),
    grad_correct,g_comm x v u,g_comm x a v,g_comm x a u,g_comm x (Γbase x a v) u]
  ring
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace Topology ContDiff

def tangentBoost (x v : E) := v-(⟪x,v⟫/(time x*(time x+1))) • x
theorem den_eq (x : E) : baseDen x=time x^2 := by rw [time_sq,baseDen,real_inner_self_eq_norm_sq]
theorem time_lineDeriv (x v : E) : HasDerivAt (fun t => time (line x v t)) (⟪x,v⟫/time x) 0 := by
  have d := (den_deriv x v).sqrt (by simpa only [line_zero] using (den_pos x).ne')
  have h (z : E) : sqrt (baseDen z)=time z := by rw [den_eq,sqrt_sq (time_pos _).le]
  simp only [line_zero,h] at d
  convert d using 1 <;> first | rfl | skip
  field_simp [(time_pos x).ne']
theorem boost_lineDeriv (x v : E) : HasDerivAt (fun t => boost x (line x v t)) (tangentBoost x v) 0 := by
  have i := (hasDerivAt_const (0:ℝ) x).inner ℝ (line_deriv x v)
  simp only [inner_zero_left,add_zero] at i
  have d := (line_deriv x v).add (((i.div_const (time x+1)).sub (time_lineDeriv x v)).smul_const x)
  convert d using 1 <;> first | rfl | skip
  unfold tangentBoost
  have h : ⟪x,v⟫/(time x+1)-⟪x,v⟫/time x= -(⟪x,v⟫/(time x*(time x+1))) := by
    field_simp [(time_pos x).ne',show time x+1≠0 by linarith [time_pos x]]; ring
  rw [h]; module
theorem tangentBoost_sq (x v : E) : ‖tangentBoost x v‖^2=g x v v := by
  rw [tangentBoost,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm v x,g,real_inner_self_eq_norm_sq,den_eq]
  have eq : ‖x‖^2=time x^2-1 := by linarith [time_sq x]
  rw [eq,real_inner_comm v x]
  field_simp [(time_pos x).ne',show time x+1≠0 by linarith [time_pos x]]
  ring

theorem hyperboloid_speed (x v : E) : Tendsto (fun t : ℝ => hd x (line x v t)/|t|) (𝓝[≠] 0) (𝓝 (sqrt (g x v v))) := by
  let n (t : ℝ) := ‖boost x (line x v t)‖
  let ratio := Function.update (fun u : ℝ => (arsinh u-arsinh 0)/(u-0)) 0 1
  have dc : HasDerivAt arsinh 1 0 := by simpa using hasDerivAt_arsinh (0:ℝ)
  have rc : ContinuousAt ratio 0 := dc.continuousAt_div
  have nc : Continuous n := ((boost_cont x).comp (show Continuous (line x v) from continuous_const.add (continuous_id.smul continuous_const))).norm
  have z : n 0=0 := by simp [n,line_zero,boost_self]
  have R : Tendsto (fun t => ratio (n t)) (𝓝[≠] 0) (𝓝 1) := by
    have nlim : Tendsto n (𝓝[≠] 0) (𝓝 0) := by
      simpa only [z] using (nc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    have aa := rc.tendsto.comp nlim
    simpa only [z,ratio,Function.update_self,Function.comp_def] using aa
  have d := (boost_lineDeriv x v).tendsto_slope_zero.norm
  have N : Tendsto (fun t : ℝ => n t/|t|) (𝓝[≠] 0) (𝓝 ‖tangentBoost x v‖) := by
    simpa only [zero_add,line_zero,boost_self,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,n,div_eq_inv_mul] using d
  have E (t : ℝ) : ratio (n t)*(n t/|t|)=hd x (line x v t)/|t| := by
    have a : arsinh (n t)=hd x (line x v t) := by change arsinh ‖boost x (line x v t)‖=_; rw [←sinh_hd,arsinh_sinh]
    rw [←a]
    by_cases n0 : n t=0
    · simp [n0,ratio]
    · simp only [ratio,Function.update_of_ne n0,arsinh_zero,sub_zero]
      field_simp [n0]
  have H := R.mul N
  simp_rw [E] at H
  simpa only [←tangentBoost_sq,sqrt_sq (norm_nonneg _),one_mul] using H

theorem nearby_weight {w : E → ℝ} (wc : Continuous w) (x : E) {ε : ℝ} (ep : 0<ε) :
    ∃ d : ℝ,0<d ∧ ∀ y,hd x y<d → |w y-w x|<ε := by
  have c : Continuous (fun u => |w (boost (-x) u)-w x|) := ((wc.comp (boost_cont _)).sub continuous_const).abs
  obtain ⟨r,rp,rb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt c continuous_const).mem_nhds (x:=(0:E))
    (by simpa [boost_zero] using ep))
  refine ⟨arsinh r,arsinh_pos_iff.mpr rp,?_⟩
  intro y hy
  have h : boost x y∈ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,←sinh_hd]
    simpa using sinh_lt_sinh.mpr hy
  have out : |w (boost (-x) (boost x y))-w x|<ε := rb h
  simpa [boost_inverse] using out

theorem local_deformation {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) (x : E) {ε : ℝ} (ep : 0<ε) :
    ∃ d : ℝ,0<d ∧ ∀ y,hd x y<d → (w x-ε)*hd x y≤deformed w x y ∧ deformed w x y≤(w x+ε)*hd x y := by
  obtain ⟨r,rp,near⟩ := nearby_weight wc x ep
  let d := min (r/2) (r/(2*(w x+1)))
  have wp : 0<w x+1 := by linarith [w1 x]
  have dp : 0<d := lt_min (by positivity) (by positivity)
  refine ⟨d,dp,?_⟩
  intro y hy
  let L := hd x y
  have l0 : 0≤L := hd_nonneg x y
  have ld : L<r/2 := hy.trans_le (min_le_left ..)
  have costBd : (w x-ε)*L≤r := by
    have b := (lt_div_iff₀ (show 0<2*(w x+1) by positivity)).mp (hy.trans_le (min_le_right ..))
    nlinarith [mul_nonneg l0 ep.le,mul_nonneg l0 (zero_le_one.trans (w1 x))]
  constructor
  · apply le_csInf (lengths_ne w x y)
    rintro _ ⟨T,γ,ad,rfl⟩
    have c := wc.comp ad.continuous
    have e0 := lower_integral c ad.nonneg (fun t _ => w1 (γ t))
    change (w x-ε)*L≤energy w γ T
    by_cases Tsmall : T<r
    · by_cases nonneg : 0≤w x-ε
      · have h (t : ℝ) (ht : t∈Icc (0:ℝ) T) : w x-ε≤w (γ t) := by
          have a := ad.speed_le_one 0 ⟨le_rfl,ad.nonneg⟩ t ht ht.1
          rw [ad.start_eq,sub_zero] at a
          have b := (abs_lt.mp (near _ ((a.trans ht.2).trans_lt Tsmall))).1; linarith
        have q := lower_integral c ad.nonneg h
        calc
          _ ≤ (w x-ε)*T := mul_le_mul_of_nonneg_left (baseline ad) nonneg
          _ ≤ _ := by simpa [energy,mul_comm] using q
      · have z := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge nonneg) l0
        apply z.trans
        unfold energy
        exact ad.nonneg.trans (by simpa using e0)
    · apply costBd.trans ((le_of_not_gt Tsmall).trans ?_)
      simpa [energy] using e0
  · by_cases e : x=y
    · subst y
      rw [hd_self,mul_zero]
      apply csInf_le (bounds wc w1 x x); exact ⟨0,fun _ => x,⟨le_rfl,continuous_const,rfl,rfl,fun s _ t _ st => by rw [hd_self]; linarith⟩,by simp [energy]⟩
    · have pos : 0<hd x y := l0.lt_of_ne (fun z => e ((hd_zero_iff _ _).mp z.symm))
      have a := csInf_le (bounds wc w1 x y) (show energy w (geodesic x y) (hd x y)∈lengths w x y from ⟨_,_,geo_adm pos,rfl⟩)
      apply a.trans
      have h (t : ℝ) (ht : t∈Icc (0:ℝ) (hd x y)) : w (geodesic x y t)≤w x+ε := by
        have eq := geo_dist pos 0 t
        rw [geo_zero,zero_sub,abs_neg,abs_of_nonneg ht.1] at eq
        have u := (abs_lt.mp (near _ (eq ▸ (ht.2.trans_lt (ld.trans (by linarith)))))).2
        linarith
      have cmp := intervalIntegral.integral_mono_on (μ:=volume) pos.le ((wc.comp (geo_cont x y)).intervalIntegrable ..) (continuous_const.intervalIntegrable ..) h
      simpa [energy,mul_comm,add_mul,mul_add] using cmp

theorem deformed_ratio {w : E → ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) (x : E) :
    Tendsto (fun y => deformed w x y/hd x y) (𝓝[≠] x) (𝓝 (w x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨d,dp,b⟩ := local_deformation wc w1 x (show 0<ε/2 by linarith)
  have ev : ∀ᶠ y in 𝓝 x,hd x y<d :=
    (isOpen_lt (hd_cont x) continuous_const).mem_nhds (by simpa [hd_self] using dp)
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y small ne
  have pos : 0<hd x y := (hd_nonneg _ _).lt_of_ne (fun z => ne ((hd_zero_iff x y).mp z.symm).symm)
  have lo := (le_div_iff₀ pos).mpr (b y small).1
  have hi := (div_le_iff₀ pos).mpr (b y small).2
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- The intrinsic travel-time infimum has exactly the tangent norm of the conformal
hyperboloid tensor used to compute sectional curvature and its derivatives. -/
theorem deformed_tensor_speed {f : E → ℝ} (hf : Continuous f) (nonneg : ∀ x,0≤f x)
    {e : ℝ} (ep : 0≤e) (x v : E) :
    Tendsto (fun t : ℝ => deformed (fun z => exp (e*f z)) x (line x v t)/|t|) (𝓝[≠] 0)
      (𝓝 (sqrt (metricTensor f e x v v))) := by
  let w (z : E) := exp (e*f z)
  have wc : Continuous w := continuous_exp.comp (continuous_const.mul hf)
  have w1 (z : E) : 1≤w z := one_le_exp_iff.mpr (mul_nonneg ep (nonneg z))
  have eT : sqrt (metricTensor f e x v v)=w x*sqrt (g x v v) := by
    unfold metricTensor w
    rw [sqrt_mul (exp_pos _).le,show 2*e*f x=e*f x+e*f x by ring,exp_add,←sq,sqrt_sq (exp_pos _).le]
  rw [eT]
  by_cases vv : v=0
  · subst v
    have zero : deformed w x x=0 := by
      obtain ⟨_,dp,H⟩ := local_deformation wc w1 x zero_lt_one
      have a := H x (by simpa [hd_self] using dp)
      simp only [hd_self,mul_zero] at a; exact le_antisymm a.2 a.1
    change Tendsto (fun t : ℝ => deformed w x (line x 0 t)/|t|) _ _
    simpa [line,zero,g] using (tendsto_const_nhds (f:=𝓝[≠] (0:ℝ)) (x:=(0:ℝ)))
  · have path : Tendsto (line x v) (𝓝[≠] 0) (𝓝[≠] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have c : Continuous (line x v) := continuous_const.add (continuous_id.smul continuous_const)
        simpa only [line_zero] using (c.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with t (hn : t≠0)
        change line x v t≠x; simpa [line,smul_eq_zero,hn,vv]
    have h := ((deformed_ratio wc w1 x).comp path).mul (hyperboloid_speed x v)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (hn : t≠0)
    have p : hd x (line x v t)≠0 := fun eq => by
      have v0 := ((hd_zero_iff _ _).mp eq).symm
      simpa [line,smul_eq_zero,hn,vv] using v0
    change deformed w x (line x v t)/hd x (line x v t)*(hd x (line x v t)/|t|)=_
    field_simp [p]; rfl
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace Topology ContDiff

theorem hd_le_euclidean (x y : E) : hd x y≤dist x y := by
  let t := hd x y/2
  have tp : 0≤t := div_nonneg (hd_nonneg _ _) (by norm_num)
  have h := self_le_sinh_iff.mpr tp
  have A := cosh_hd x y
  have eq : hd x y = 2*t := by dsimp [t]; ring
  rw [eq,cosh_two_mul,cosh_sq,lorentz] at A
  have d := norm_sub_sq_real x y
  have a := time_sq x; have b := time_sq y
  rw [dist_eq_norm]
  by_contra! no
  have sq := sq_lt_sq₀ (norm_nonneg _) (hd_nonneg x y) |>.mpr no
  have lt := sq_le_sq₀ tp (sinh_nonneg_iff.mpr tp) |>.mpr h
  rw [eq] at sq
  nlinarith [sq_nonneg (time x-time y)]

set_option backward.isDefEq.respectTransparency false in
theorem path_error {γ : ℝ → E} {v : E} {s : ℝ} (der : HasDerivAt γ v s) :
    Tendsto (fun t : ℝ => dist (γ (s+t)) (line (γ s) v t)/|t|) (𝓝[≠] 0) (𝓝 0) := by
  have zero : HasDerivAt (fun t => γ (s+t)-line (γ s) v t) 0 0 := by
    have der' : HasDerivAt γ v (s+0) := by simpa using der
    have c := der'.scomp (0:ℝ) (show HasDerivAt (fun t : ℝ => s+t) 1 0 from by simpa using (hasDerivAt_id' (0:ℝ)).const_add s)
    have z := c.sub (line_deriv (γ s) v)
    change HasDerivAt (fun t => γ (s+t)-line (γ s) v t) ((1:ℝ) • v-v) 0 at z
    simpa only [one_smul,sub_self] using z
  have a := zero.tendsto_slope_zero.norm
  simpa only [zero_add,add_zero,line_zero,sub_self,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,norm_zero,dist_eq_norm,div_eq_inv_mul] using a

theorem transfer_rate {D : E → E → ℝ} {C : ℝ} (triangle : ∀ x y z,D x z≤D x y+D y z)
    (sym : ∀ x y,D x y=D y x) (bd : ∀ x y,D x y≤C*dist x y)
    {γ : ℝ → E} {v : E} {s b : ℝ} (der : HasDerivAt γ v s)
    (lineRate : Tendsto (fun t : ℝ => D (γ s) (line (γ s) v t)/|t|) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ => D (γ s) (γ (s+t))/|t|) (𝓝[≠] 0) (𝓝 b) := by
  let P := γ s
  let A (t : ℝ) := γ (s+t)
  let B := line (γ s) v
  have err := (tendsto_const_nhds (x:=C)).mul (path_error der)
  have lower := lineRate.sub err; have upper := lineRate.add err
  simp only [mul_zero,sub_zero,add_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper <;> intro t
  · change D P (B t)/|t|-C*(dist (A t) (B t)/|t|)≤D P (A t)/|t|
    have l := triangle P (A t) (B t); have u := bd (A t) (B t)
    rw [←mul_div_assoc,←sub_div]; exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg t)
  · change D P (A t)/|t|≤D P (B t)/|t|+C*(dist (A t) (B t)/|t|)
    have l := triangle P (B t) (A t); rw [sym (B t) (A t)] at l
    have u := bd (A t) (B t)
    rw [←mul_div_assoc,←add_div]; exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg t)

theorem geo_smooth (p q : E) : ContDiff ℝ ∞ (geodesic p q) := by
  have timeSmooth : ContDiff ℝ ∞ time := by
    have d : ContDiff ℝ ∞ baseDen := contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
    have h := d.sqrt (fun x => (den_pos x).ne')
    convert h using 1
    funext x; rw [den_eq,sqrt_sq (time_pos _).le]
  have bs (a : E) : ContDiff ℝ ∞ (boost a) :=
    contDiff_id.add (((contDiff_const.inner ℝ contDiff_id).div_const (time a+1) |>.sub timeSmooth).smul contDiff_const)
  exact (bs _).comp ((contDiff_sinh).smul contDiff_const)

theorem geo_speed {p q : E} (pos : 0<hd p q) (s : ℝ) :
    sqrt (g (geodesic p q s) (deriv (geodesic p q) s) (deriv (geodesic p q) s))=1 := by
  have der := (geo_smooth p q).differentiable (by simp) s
  have rate := transfer_rate hd_triangle hd_symm (C:=1) (fun x y => by simpa using hd_le_euclidean x y)
    der.hasDerivAt (hyperboloid_speed _ _)
  apply tendsto_nhds_unique rate
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t≠0)
  change 1=hd (geodesic p q s) (geodesic p q (s+t))/|t|
  rw [geo_dist pos]; simp [abs_ne_zero.mpr ht]

theorem growth_bound {F H : ℝ → ℝ} {a b : ℝ} (ab : a≤b) (fc : ContinuousOn F (Icc a b)) (hc : Continuous H)
    (bound : ∀ s∈Ico a b,∀ r,H s<r → ∃ᶠ t in 𝓝[>] s,slope F s t<r) : F b-F a≤∫ t in a..b,H t := by
  let B (u : ℝ) := F a+∫ t in a..u,H t
  have deriv (x : ℝ) : HasDerivAt B (H x) x := (integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have cont : Continuous B := continuous_iff_continuousAt.mpr (fun x => (deriv x).continuousAt)
  have h := image_le_of_liminf_slope_right_le_deriv_boundary fc (show F a≤B a by simp [B]) cont.continuousOn
    (fun x _ => (deriv x).hasDerivWithinAt) bound (x:=b) ⟨ab,le_rfl⟩
  dsimp [B] at h; linarith

theorem continuous_dist_left {D : E → E → ℝ} (triangle : ∀ x y z,D x z≤D x y+D y z) (sym : ∀ x y,D x y=D y x)
    {C : ℝ} (bd : ∀ x y,D x y≤C*dist x y) (p : E) : Continuous (D p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr; intro ε ep
  have e : ∀ᶠ y in 𝓝 x,C*dist x y<ε := (isOpen_lt (continuous_const.mul (continuous_const.dist continuous_id)) continuous_const).mem_nhds
    (by simpa using ep)
  filter_upwards [e] with y hy
  rw [Real.dist_eq,abs_lt]
  have a := triangle p x y; have b := triangle p y x; rw [sym y x] at b
  constructor <;> linarith [bd x y]
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace Topology ContDiff

def tensorSpeed (f : E → ℝ) (e : ℝ) (γ : ℝ → E) (t : ℝ) :=
  sqrt (metricTensor f e (γ t) (deriv γ t) (deriv γ t))
/-- Finite piecewise C¹ paths. Each leg costs the integral of the norm of its
velocity in the conformal tensor, and a chain may be traversed in reverse. -/
inductive ArcChain (f : E → ℝ) (e : ℝ) : E → E → ℝ → Prop
  | constant (p) : ArcChain f e p p 0
  | leg (γ : ℝ → E) (a b : ℝ) (hab : a≤b) (smooth : ContDiff ℝ 1 γ) :
    ArcChain f e (γ a) (γ b) (∫ t in a..b,tensorSpeed f e γ t)
  | reverse {p q l} : ArcChain f e p q l → ArcChain f e q p l
  | append {p q r a b} : ArcChain f e p q a → ArcChain f e q r b → ArcChain f e p r (a+b)
def riemannianDist (f : E → ℝ) (e : ℝ) (x y : E) := sInf {l | ArcChain f e x y l}

theorem chain_ne (f : E → ℝ) (e : ℝ) (p q : E) : {l | ArcChain f e p q l}.Nonempty := by
  by_cases eq : p=q
  · subst q; exact ⟨0,.constant _⟩
  · have pos := (hd_nonneg p q).lt_of_ne (fun h => eq ((hd_zero_iff _ _).mp h.symm))
    refine ⟨∫ t in (0:ℝ)..hd p q,tensorSpeed f e (geodesic p q) t,?_⟩
    simpa [geo_zero,geo_end pos] using ArcChain.leg (f:=f) (e:=e) (geodesic p q) 0 (hd p q) pos.le ((geo_smooth _ _).of_le (by simp))
theorem ArcChain.nonneg {f : E → ℝ} {e : ℝ} {p q : E} {l : ℝ} (hl : ArcChain f e p q l) : 0≤l := by
  induction hl with
  | constant => exact le_rfl
  | leg γ a b hab hc => exact integral_nonneg hab (fun _ _ => sqrt_nonneg _)
  | reverse _ ih => exact ih
  | append _ _ ih ij => exact add_nonneg ih ij
theorem chain_bounded (f : E → ℝ) (e : ℝ) (p q : E) : BddBelow {l | ArcChain f e p q l} :=
  ⟨0,fun _ h => ArcChain.nonneg h⟩
theorem riemannian_symm (f : E → ℝ) (e : ℝ) (p q : E) : riemannianDist f e p q=riemannianDist f e q p :=
  congrArg sInf (Set.ext (fun _ => ⟨ArcChain.reverse,ArcChain.reverse⟩))
theorem riemannian_triangle (f : E → ℝ) (e : ℝ) (p q r : E) :
    riemannianDist f e p r≤riemannianDist f e p q+riemannianDist f e q r := by
  by_contra! h
  let ε := (riemannianDist f e p r-(riemannianDist f e p q+riemannianDist f e q r))/3
  have ep : 0<ε := by dsimp [ε]; linarith
  obtain ⟨a,ad,ha⟩ := exists_lt_of_csInf_lt (chain_ne f e p q)
    (show riemannianDist f e p q<riemannianDist f e p q+ε by linarith)
  obtain ⟨b,bd,hb⟩ := exists_lt_of_csInf_lt (chain_ne f e q r)
    (show riemannianDist f e q r<riemannianDist f e q r+ε by linarith)
  have le := csInf_le (chain_bounded f e p r) (ArcChain.append ad bd)
  change riemannianDist f e p r≤a+b at le
  dsimp [ε] at *; linarith

theorem geo_integral_upper (f : E → ℝ) (e : ℝ) {p q : E} (pos : 0<hd p q) :
    riemannianDist f e p q≤∫ t in (0:ℝ)..hd p q,exp (e*f (geodesic p q t)) := by
  apply csInf_le (chain_bounded f e p q)
  have chain := ArcChain.leg (f:=f) (e:=e) (geodesic p q) 0 (hd p q) pos.le ((geo_smooth _ _).of_le (by simp))
  have speed (t : ℝ) : tensorSpeed f e (geodesic p q) t=exp (e*f (geodesic p q t)) := by
    unfold tensorSpeed metricTensor
    rw [sqrt_mul (exp_pos _).le,geo_speed pos,show 2*e*f _=e*f (geodesic p q t)+e*f (geodesic p q t) by ring,
      exp_add,←sq,sqrt_sq (exp_pos _).le,mul_one]
  simp only [speed,geo_zero,geo_end pos] at chain; exact chain

theorem upper_from_geo {f : E → ℝ} (fc : Continuous f) (e : ℝ) (p q : E) {C : ℝ}
    (bound : ∀ t∈Icc (0:ℝ) (hd p q),exp (e*f (geodesic p q t))≤C) :
    riemannianDist f e p q≤C*hd p q := by
  by_cases eq : p=q
  · subst q; rw [hd_self,mul_zero]; exact csInf_le (chain_bounded ..) (ArcChain.constant p)
  · have pos := (hd_nonneg p q).lt_of_ne (fun h => eq ((hd_zero_iff _ _).mp h.symm))
    apply (geo_integral_upper f e pos).trans
    have c : Continuous (fun t => exp (e*f (geodesic p q t))) := continuous_exp.comp (continuous_const.mul (fc.comp (geo_cont p q)))
    have cmp := integral_mono_on (μ:=volume) pos.le (c.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) bound
    simpa [mul_comm] using cmp

theorem piecewise_lower {f : E → ℝ} (fc : Continuous f) (nn : ∀ x,0≤f x) {e C : ℝ} (ep : 0≤e)
    (wC : ∀ x,exp (e*f x)≤C) (p q : E) : deformed (fun x => exp (e*f x)) p q≤riemannianDist f e p q := by
  let w (x : E) := exp (e*f x)
  have wc : Continuous w := continuous_exp.comp (continuous_const.mul fc)
  have w1 (x : E) : 1≤w x := one_le_exp_iff.mpr (mul_nonneg ep (nn x))
  have cp : 0≤C := (exp_pos _).le.trans (wC 0)
  let D := deformed w
  have db (x y : E) : D x y≤C*dist x y := (deformed_le wc w1 wC _ _).trans (mul_le_mul_of_nonneg_left (hd_le_euclidean x y) cp)
  have tri := deformed_triangle wc w1
  have dc (x : E) : Continuous (D x) := continuous_dist_left tri deformed_symm db x
  apply le_csInf (chain_ne _ _ _ _)
  intro l path; change ArcChain f e p q l at path
  induction path with
  | constant x => simpa [hd_self] using deformed_le wc w1 wC x x
  | reverse _ ih => rwa [deformed_symm]
  | append _ _ ih ij => exact (tri ..).trans (add_le_add ih ij)
  | leg γ a b hab smooth =>
    let H := tensorSpeed f e γ
    have vg := smooth.continuous_deriv (by norm_num)
    have gc : Continuous (fun t => g (γ t) (deriv γ t) (deriv γ t)) := by
      unfold g baseDen
      fun_prop (disch := intro x; exact (den_pos _).ne')
    have hc : Continuous H := continuous_sqrt.comp ((continuous_exp.comp (continuous_const.mul (fc.comp smooth.continuous))).mul gc)
    have estimate := growth_bound (F:=fun t => D (γ a) (γ t)) hab ((dc _).comp smooth.continuous).continuousOn hc
    have zero : D (γ a) (γ a)=0 := le_antisymm (by simpa [hd_self] using deformed_le wc w1 wC (γ a) (γ a))
      (by simpa [hd_self] using hd_le_deformed wc w1 (γ a) (γ a))
    change D (γ a) (γ b)≤ ∫ t in a..b,H t
    rw [←sub_zero (D (γ a) (γ b)),←zero]
    apply estimate
    intro s hs r hr
    have rate := transfer_rate tri deformed_symm db ((smooth.differentiable (by norm_num) s).hasDerivAt)
      (deformed_tensor_speed fc nn ep (γ s) (deriv γ s))
    have shift : Tendsto (fun t : ℝ => t-s) (𝓝[>] s) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_,?_⟩
      · have c : Continuous (fun t : ℝ => t-s) := continuous_id.sub continuous_const
        simpa using (c.continuousAt (x:=s)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi s))
      · filter_upwards [self_mem_nhdsWithin] with t (gt : s<t); exact (sub_pos.mpr gt).ne'
    have ev := (rate.comp shift).eventually (Iio_mem_nhds hr)
    apply Filter.Eventually.frequently
    filter_upwards [ev,self_mem_nhdsWithin] with t small (gt : s<t)
    change D (γ s) (γ (s+(t-s)))/|t-s|<r at small
    rw [add_sub_cancel,abs_of_pos (sub_pos.mpr gt)] at small
    rw [slope_def_field]; apply lt_of_le_of_lt _ small
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr gt.le)
    linarith [tri (γ a) (γ s) (γ t)]

theorem piecewise_upper {f : E → ℝ} (fc : Continuous f) (nn : ∀ x,0≤f x) {e C : ℝ} (ep : 0≤e)
    (wC : ∀ x,exp (e*f x)≤C) (p q : E) : riemannianDist f e p q≤deformed (fun x => exp (e*f x)) p q := by
  let w (x : E) := exp (e*f x)
  have wc : Continuous w := continuous_exp.comp (continuous_const.mul fc)
  have ww (x : E) : 0<w x := exp_pos _
  have cp : 0≤C := (ww 0).le.trans (wC 0)
  let P := riemannianDist f e
  have pb (x y : E) : P x y≤C*dist x y := (upper_from_geo fc e _ _ (fun t _ => wC _)).trans (mul_le_mul_of_nonneg_left (hd_le_euclidean _ _) cp)
  have tri := riemannian_triangle f e
  have pc : Continuous (P p) := continuous_dist_left tri (riemannian_symm _ _) pb p
  have zero : P p p=0 := le_antisymm (csInf_le (chain_bounded ..) (ArcChain.constant p))
    (le_csInf (chain_ne ..) (fun _ hl => ArcChain.nonneg hl))
  apply le_csInf (lengths_ne _ _ _)
  rintro _ ⟨T,γ,adm,rfl⟩
  have bound := growth_bound (F:=fun t => P p (γ t)) adm.nonneg (pc.comp adm.continuous).continuousOn (wc.comp adm.continuous)
  rw [adm.start_eq,adm.finish_eq,zero,sub_zero] at bound
  apply bound
  intro s hs r hr
  let ε := (r-w (γ s))/2
  have ep' : 0<ε := by dsimp [ε]; change w (γ s)<r at hr; linarith
  obtain ⟨d,dp,near⟩ := nearby_weight wc (γ s) ep'
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s<s+d by linarith))] with t (gt : s<t) (endpt : t<T) (close : t<s+d)
  have h := adm.speed_le_one s ⟨hs.1,hs.2.le⟩ t ⟨hs.1.trans gt.le,endpt.le⟩ gt.le
  have nearbound (u : ℝ) (hu : u∈Icc 0 (hd (γ s) (γ t))) : w (geodesic (γ s) (γ t) u)≤w (γ s)+ε := by
    by_cases eq : γ s=γ t
    · rw [eq,hd_self] at hu; have e0 : u=0 := le_antisymm hu.2 hu.1
      rw [e0,geo_zero]; linarith
    · have pos := (hd_nonneg _ _).lt_of_ne (fun z => eq ((hd_zero_iff _ _).mp z.symm))
      have ge := geo_dist pos 0 u; rw [geo_zero,zero_sub,abs_neg,abs_of_nonneg hu.1] at ge
      have lh : hd (γ s) (geodesic (γ s) (γ t) u)<d := by rw [ge]; linarith [hu.2]
      linarith [(abs_lt.mp (near _ lh)).2]
  have xy := upper_from_geo fc e (γ s) (γ t) nearbound
  change P (γ s) (γ t)≤(w (γ s)+ε)*hd (γ s) (γ t) at xy
  have a := xy.trans (mul_le_mul_of_nonneg_left h (by linarith [ww (γ s)]))
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr gt)]
  apply lt_of_le_of_lt (show P p (γ t)-P p (γ s)≤(w (γ s)+ε)*(t-s) by linarith [tri p (γ s) (γ t)]) 
  apply mul_lt_mul_of_pos_right _ (sub_pos.mpr gt)
  dsimp [ε]; change w (γ s)<r at hr; linarith

/-- The travel-time metric in the shattering theorem is the induced Riemannian distance
of precisely the conformal tensor from the curvature calculation. -/
theorem deformed_eq_riemannian {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (co : HasCompactSupport f)
    (nn : ∀ x,0≤f x) {e : ℝ} (ep : 0≤e) (p q : E) :
    deformed (fun x => exp (e*f x)) p q=riemannianDist f e p q := by
  obtain ⟨C,hC⟩ := hf.continuous.bounded_above_of_compact_support co
  have bd (x : E) : exp (e*f x)≤exp (e*C) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) ep)
  exact le_antisymm (piecewise_lower hf.continuous nn ep bd p q) (piecewise_upper hf.continuous nn ep bd p q)
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric Function
open scoped RealInnerProductSpace Topology ContDiff

def dirD {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (F : E → B) (x a : E) :=
  deriv (fun t : ℝ => F (line x a t)) 0
def riemann (f : E → ℝ) (e : ℝ) (x a b c : E) :=
  dirD (fun z => Γ f e z b c) x a-dirD (fun z => Γ f e z a c) x b+
    Γ f e x a (Γ f e x b c)-Γ f e x b (Γ f e x a c)
def tensorR (f : E → ℝ) (e : ℝ) (x : E) (v : Fin 4 → E) :=
  metricTensor f e x (riemann f e x (v 0) (v 1) (v 2)) (v 3)
def wedge (f : E → ℝ) (e : ℝ) (x : E) (v : Fin 4 → E) :=
  metricTensor f e x (v 0) (v 2)*metricTensor f e x (v 1) (v 3)-
  metricTensor f e x (v 1) (v 2)*metricTensor f e x (v 0) (v 3)

theorem g_smul_right (x u v : E) (a : ℝ) : g x u (a • v)=a*g x u v := by
  rw [g_comm x u _,g_smul,g_comm x v u]
theorem g_sub (x u v w : E) : g x (u-v) w=g x u w-g x v w := by
  unfold g; rw [inner_sub_left,inner_sub_right]; ring
theorem gamma_deriv0 (x a b c : E) : dirD (fun y => Γbase y b c) x a=
    (-g x b c) • a+(-(g x (Γbase x a b) c+g x b (Γbase x a c))) • x := by
  have d := ((g_deriv x a b c).neg.smul (line_deriv x a)).deriv
  change _ = (-g (line x a 0) b c) • a + (-(g x (Γbase x a b) c+g x b (Γbase x a c))) • line x a 0 at d
  have h := show ((-fun t => g (line x a t) b c) • line x a) = (fun t => Γbase (line x a t) b c) by funext t; rfl
  rw [h,line_zero] at d; exact d

theorem riemann_base (f : E → ℝ) (x a b c : E) : riemann f 0 x a b c=g x a c • b-g x b c • a := by
  simp only [riemann,gamma0]
  rw [gamma_deriv0,gamma_deriv0]
  simp only [Γbase,g_smul,g_smul_right]
  rw [g_comm x b a]
  module

theorem tensor_base (f : E → ℝ) (x : E) (v : Fin 4 → E) : tensorR f 0 x v=wedge f 0 x v := by
  simp only [tensorR,wedge,metricTensor,riemann_base,g_sub,g_smul,mul_zero,zero_mul,exp_zero,one_mul]

abbrev Tensor (n : ℕ) := E → (Fin n → E) → ℝ
def cov {n : ℕ} (f : E → ℝ) (e : ℝ) (A : Tensor n) : Tensor (n+1) :=
  fun x v => dirD (fun y => A y (Fin.tail v)) x (v 0)-
    ∑ i : Fin n,A x (Function.update (Fin.tail v) i (Γ f e x (v 0) (Fin.tail v i)))
def covs {n : ℕ} (f : E → ℝ) (e : ℝ) (A : Tensor n) : (j : ℕ) → Tensor (n+j)
  | 0 => A
  | j+1 => cov f e (covs f e A j)

theorem cov_wedge (f : E → ℝ) (e : ℝ) (sm : ContDiff ℝ ∞ f) (x : E) (v : Fin 5 → E) :
    cov f e (wedge f e) x v=0 := by
  let a := v 0
  let V := Fin.tail v
  have h (i j : Fin 4) := metric_compatible sm e x a (V i) (V j)
  have d := ((h 0 2).mul (h 1 3)).sub ((h 1 2).mul (h 0 3))
  have D := d.deriv
  simp only [line_zero] at D
  change dirD (fun y => wedge f e y V) x a-∑ i : Fin 4,wedge f e x (Function.update V i (Γ f e x a (V i)))=0
  change dirD (fun y => wedge f e y V) x a=_ at D
  rw [D,Fin.sum_univ_four]
  simp [wedge,Function.update,Fin.isValue]
  ring
theorem cov_zero {n : ℕ} (f : E → ℝ) (e : ℝ) : cov f e (fun _ _ => (0:ℝ) : Tensor n)=0 := by
  funext x v
  simp [cov,dirD]
theorem higher_base (f : E → ℝ) (sm : ContDiff ℝ ∞ f) (j : ℕ) :
    covs f 0 (tensorR f 0) (j+1)=0 := by
  induction j with
  | zero =>
    change cov f 0 (tensorR f 0)=0
    rw [show tensorR f 0=wedge f 0 by funext x v; exact tensor_base f x v]
    funext x v; exact cov_wedge f 0 sm x v
  | succ j ih =>
    change cov f 0 (covs f 0 (tensorR f 0) (j+1))=0
    rw [ih]; exact cov_zero f 0
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric Function
open scoped RealInnerProductSpace Topology ContDiff

section Generic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x a b c : X → E} {e : X → ℝ} {f : E → ℝ}

theorem smooth_g (hx : ContDiff ℝ ∞ x) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => g (x z) (a z) (b z)) := by
  unfold g
  exact (ha.inner ℝ hb).sub (((hx.inner ℝ ha).mul (hx.inner ℝ hb)).div
    (contDiff_const.add (hx.inner ℝ hx)) (fun z => (den_pos (x z)).ne'))
theorem smooth_tensor (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e) (hx : ContDiff ℝ ∞ x)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => metricTensor f (e z) (x z) (a z) (b z)) :=
  (((contDiff_const.mul he).mul (hf.comp hx)).exp).mul (smooth_g hx ha hb)
theorem smooth_gamma (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e) (hx : ContDiff ℝ ∞ x)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => Γ f (e z) (x z) (a z) (b z)) := by
  have D : ContDiff ℝ ∞ (fun z => fderiv ℝ f (x z)) := (hf.fderiv_right (by simp)).comp hx
  have F : ContDiff ℝ ∞ (fun z => flatGrad f (x z)) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp D
  have G : ContDiff ℝ ∞ (fun z => grad f (x z)) := F.add ((hx.inner ℝ F).smul hx)
  have ab := smooth_g hx ha hb
  exact (ab.neg.smul hx).add (he.smul ((((D.clm_apply ha).smul hb).add ((D.clm_apply hb).smul ha)).sub (ab.smul G)))
theorem smooth_dir {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : X → E → B}
    (h : ContDiff ℝ ∞ (uncurry F)) (hx : ContDiff ℝ ∞ x) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun z => dirD (F z) (x z) (a z)) := by
  apply ContDiff.fderiv_apply (m:=∞) (f:=fun (z : X) (t : ℝ) => F z (line (x z) (a z) t)) _ contDiff_const contDiff_const (by simp)
  exact h.comp (contDiff_fst.prodMk ((hx.comp contDiff_fst).add (contDiff_snd.smul (ha.comp contDiff_fst))))
theorem smooth_riemann (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e) (hx : ContDiff ℝ ∞ x)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun z => riemann f (e z) (x z) (a z) (b z) (c z)) := by
  have D {m n l : X → E} (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n) (hl : ContDiff ℝ ∞ l) :
      ContDiff ℝ ∞ (fun z => dirD (fun y => Γ f (e z) y (n z) (l z)) (x z) (m z)) :=
    smooth_dir (smooth_gamma hf (he.comp contDiff_fst) contDiff_snd (hn.comp contDiff_fst) (hl.comp contDiff_fst)) hx hm
  exact (((D ha hb hc).sub (D hb ha hc)).add (smooth_gamma hf he hx ha (smooth_gamma hf he hx hb hc))).sub
    (smooth_gamma hf he hx hb (smooth_gamma hf he hx ha hc))
end Generic

def SmoothFamily {n : ℕ} (F : ℝ → Tensor n) :=
  ContDiff ℝ ∞ (fun z : ℝ×E×(Fin n → E) => F z.1 z.2.1 z.2.2)
theorem smooth_apply {n} {F : ℝ → Tensor n} (h : SmoothFamily F) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : X → ℝ} {x : X → E} {v : X → Fin n → E} (he : ContDiff ℝ ∞ e) (hx : ContDiff ℝ ∞ x) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z => F (e z) (x z) (v z)) := h.comp (he.prodMk (hx.prodMk hv))
theorem smooth_R {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : SmoothFamily (tensorR f) := by
  let X := ℝ×E×(Fin 4 → E)
  have vi (i : Fin 4) : ContDiff ℝ ∞ (fun z : X => z.2.2 i) := by dsimp [X]; fun_prop
  exact smooth_tensor hf contDiff_fst (contDiff_fst.comp contDiff_snd)
    (smooth_riemann hf contDiff_fst (contDiff_fst.comp contDiff_snd) (vi 0) (vi 1) (vi 2)) (vi 3)
theorem smooth_wedge {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : SmoothFamily (wedge f) := by
  let X := ℝ×E×(Fin 4 → E)
  have vi (i : Fin 4) : ContDiff ℝ ∞ (fun z : X => z.2.2 i) := by dsimp [X]; fun_prop
  have gij (i j : Fin 4) := smooth_tensor hf contDiff_fst (contDiff_fst.comp contDiff_snd) (vi i) (vi j)
  exact ((gij 0 2).mul (gij 1 3)).sub ((gij 1 2).mul (gij 0 3))
theorem smooth_cov {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ} {F : ℝ → Tensor n} (h : SmoothFamily F) :
    SmoothFamily (fun e => cov f e (F e)) := by
  let X := ℝ×E×(Fin (n+1) → E)
  have vi (i : Fin (n+1)) : ContDiff ℝ ∞ (fun z : X => z.2.2 i) := by dsimp [X]; fun_prop
  have vt : ContDiff ℝ ∞ (fun z : X => Fin.tail z.2.2) := contDiff_pi.mpr (fun i => vi i.succ)
  have D : ContDiff ℝ ∞ (fun z : X => dirD (fun y => F z.1 y (Fin.tail z.2.2)) z.2.1 (z.2.2 0)) :=
    smooth_dir (smooth_apply h (contDiff_fst.comp contDiff_fst) contDiff_snd (vt.comp contDiff_fst))
      (contDiff_fst.comp contDiff_snd) (vi 0)
  apply D.sub
  apply ContDiff.sum (fun i _ => ?_)
  apply smooth_apply h contDiff_fst (contDiff_fst.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro j
  by_cases eq : j=i
  · subst j
    simp only [Function.update_self]
    exact smooth_gamma hf contDiff_fst (contDiff_fst.comp contDiff_snd) (vi 0) (vi i.succ)
  · simp only [Function.update_of_ne eq]
    exact vi j.succ
theorem smooth_covs {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ} {F : ℝ → Tensor n} (h : SmoothFamily F) (j : ℕ) :
    SmoothFamily (fun e => covs f e (F e) j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact smooth_cov hf ih
end ComparisonH2

namespace ComparisonH2
open Real Set Metric Filter Function
open scoped RealInnerProductSpace Topology ContDiff

theorem gamma_off {f : E → ℝ} {x : E} (hx : x∉tsupport f) (e : ℝ) (a b : E) :
    Γ f e x a b=Γ f 0 x a b := by
  simp [Γ,grad,flatGrad,fderiv_of_notMem_tsupport ℝ hx]
theorem metric_off {f : E → ℝ} {x : E} (hx : x∉tsupport f) (e : ℝ) (a b : E) :
    metricTensor f e x a b=g x a b := by simp [metricTensor,image_eq_zero_of_notMem_tsupport hx]
theorem line_cont (x a : E) : Continuous (line x a) := continuous_const.add (continuous_id.smul continuous_const)
theorem dir_off {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {F G : E → B} {f : E → ℝ}
    (h : ∀ x∉tsupport f,F x=G x) {x : E} (hx : x∉tsupport f) (a : E) : dirD F x a=dirD G x a := by
  have ev := ((isClosed_tsupport f).isOpen_compl.preimage (line_cont x a)).mem_nhds (x:=(0:ℝ))
    (show line x a 0∉tsupport f by simpa [line_zero] using hx)
  have ev' : ∀ᶠ t in 𝓝 (0:ℝ),line x a t∉tsupport f := ev
  exact Filter.EventuallyEq.deriv_eq (ev'.mono (fun t ht => h _ ht))
theorem R_off {f : E → ℝ} {x : E} (hx : x∉tsupport f) (e : ℝ) (v : Fin 4 → E) :
    tensorR f e x v=tensorR f 0 x v := by
  unfold tensorR riemann
  rw [metric_off hx,metric_off hx]
  simp only [gamma_off hx e]
  rw [dir_off (f:=f) (fun z hz => gamma_off hz e _ _) hx,dir_off (f:=f) (fun z hz => gamma_off hz e _ _) hx]
theorem wedge_off {f : E → ℝ} {x : E} (hx : x∉tsupport f) (e : ℝ) (v : Fin 4 → E) :
    wedge f e x v=wedge f 0 x v := by simp [wedge,metric_off hx]
theorem cov_off {n} {f : E → ℝ} {A B : Tensor n} (e : ℝ) (ab : ∀ x∉tsupport f,∀ v,A x v=B x v)
    {x : E} (hx : x∉tsupport f) (v : Fin (n+1) → E) : cov f e A x v=cov f 0 B x v := by
  unfold cov
  rw [dir_off (f:=f) (fun z hz => ab z hz _) hx]
  simp only [ab x hx,gamma_off hx e]
theorem iter_off {n} {f : E → ℝ} {A B : Tensor n} (e : ℝ) (ab : ∀ x∉tsupport f,∀ v,A x v=B x v)
    (j : ℕ) {x : E} (hx : x∉tsupport f) (v : Fin (n+j) → E) : covs f e A j x v=covs f 0 B j x v := by
  induction j generalizing x with
  | zero => exact ab _ hx _
  | succ j ih => exact cov_off e (fun _ hz _ => ih hz _) hx _

def BaseUnit {n : ℕ} (x : E) (v : Fin n → E) := ∀ i,g x (v i) (v i)≤1
theorem uniform_family {f : E → ℝ} (compact : HasCompactSupport f) {n : ℕ} {F : ℝ → Tensor n}
    (sm : SmoothFamily F) (zero : ∀ x v,F 0 x v=0) (off : ∀ e x,x∉tsupport f → ∀ v,F e x v=0)
    {η : ℝ} (pos : 0<η) : ∀ᶠ e in 𝓝 (0:ℝ),∀ x v,BaseUnit x v → |F e x v|<η := by
  obtain ⟨R,rp,ball⟩ := compact.isBounded.subset_closedBall_lt 0 (0:E)
  let K := tsupport f ×ˢ closedBall (0:Fin n → E) (R+1)
  have kc : IsCompact K := compact.prod (isCompact_closedBall _ _)
  let O := {z : ℝ×E×(Fin n → E) | |F z.1 z.2.1 z.2.2|<η}
  have op : IsOpen O := isOpen_lt sm.continuous.abs continuous_const
  have sub : ({0}:Set ℝ) ×ˢ K ⊆ O := by rintro ⟨e,x,v⟩ ⟨(rfl : e=0),_⟩; change |F 0 x v|<η; simpa [zero] using pos
  obtain ⟨U,V,ou,_,uz,kv,inc⟩ := generalized_tube_lemma isCompact_singleton kc op sub
  filter_upwards [ou.mem_nhds (uz (mem_singleton 0))] with e he
  intro x v hv
  by_cases hit : x∈tsupport f
  · apply inc (show (e,x,v)∈U ×ˢ V from ⟨he,kv ⟨hit,?_⟩⟩)
    simp only [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
    intro i
    have bd : ‖x‖≤R := by simpa [Metric.mem_closedBall] using ball hit
    have vi := (g_ge x (v i)).trans (hv i)
    have gs := (div_le_iff₀ (den_pos x)).mp vi
    simp only [baseDen,real_inner_self_eq_norm_sq,one_mul] at gs
    have r2 := sq_le_sq₀ (norm_nonneg _) rp.le |>.mpr bd
    nlinarith [sq_nonneg (‖v i‖-(R+1))]
  · simpa [off _ _ hit] using pos

def deltaR (f : E → ℝ) (e : ℝ) (x : E) (v : Fin 4 → E) := tensorR f e x v-wedge f e x v
theorem small_R {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (co : HasCompactSupport f)
    {η : ℝ} (pos : 0<η) : ∀ᶠ e in 𝓝 (0:ℝ),∀ x v,BaseUnit x v → |deltaR f e x v|<η := by
  refine uniform_family (F:=deltaR f) co ((smooth_R hf).sub (smooth_wedge hf)) ?_ ?_ pos
  · intro x v; exact sub_eq_zero.mpr (tensor_base f x v)
  · intro e x hx v; unfold deltaR; rw [R_off hx,wedge_off hx,tensor_base,sub_self]
theorem small_covR {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (co : HasCompactSupport f)
    (j : ℕ) {η : ℝ} (pos : 0<η) : ∀ᶠ e in 𝓝 (0:ℝ),∀ x v,BaseUnit x v →
      |covs f e (tensorR f e) (j+1) x v|<η := by
  refine uniform_family co (smooth_covs hf (smooth_R hf) (j+1)) ?_ ?_ pos
  · intro x v; rw [higher_base f hf]; rfl
  · intro e x hx v; rw [iter_off e (fun _ hz _ => R_off hz e _) (j+1) hx,higher_base f hf]; rfl
end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric Function
open scoped RealInnerProductSpace Topology ContDiff

def diffTensor (f : E → ℝ) (e : ℝ) (x : E) (v : Fin 2 → E) :=
  metricTensor f e x (v 0) (v 1)-g x (v 0) (v 1)
def metricJet (f : E → ℝ) (e : ℝ) (j : ℕ) :=
  covs (fun _ => 0) e (diffTensor f e) j

theorem iter_zero_on {f h : E → ℝ} {n : ℕ} {A : Tensor n} (e : ℝ)
    (zero : ∀ x∉tsupport f,∀ v,A x v=0) (j : ℕ) {x : E} (hx : x∉tsupport f) (v : Fin (n+j) → E) :
    covs h e A j x v=0 := by
  induction j generalizing x with
  | zero => exact zero _ hx _
  | succ j ih =>
    unfold covs cov
    rw [dir_off (f:=f) (G:=fun _=>0) (fun _ hz => ih hz _) hx]
    simp [dirD,ih hx]
theorem iter_zero {n : ℕ} (f : E → ℝ) (e : ℝ) (j : ℕ) : covs f e (0:Tensor n) j=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change cov f e (covs f e (0:Tensor n) j)=0
    rw [ih]; exact cov_zero f e

theorem small_metric {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (co : HasCompactSupport f)
    (j : ℕ) {η : ℝ} (pos : 0<η) :
    ∀ᶠ e in 𝓝 (0:ℝ),∀ x v,BaseUnit x v → |metricJet f e j x v|<η := by
  have diffSmooth : SmoothFamily (diffTensor f) := by
    let X := ℝ×E×(Fin 2 → E)
    have vi (i : Fin 2) : ContDiff ℝ ∞ (fun z : X => z.2.2 i) := by dsimp [X]; fun_prop
    exact (smooth_tensor hf contDiff_fst (contDiff_fst.comp contDiff_snd) (vi 0) (vi 1)).sub
      (smooth_g (contDiff_fst.comp contDiff_snd) (vi 0) (vi 1))
  refine uniform_family co (smooth_covs (f:=fun _=>0) contDiff_const diffSmooth j) ?_ ?_ pos
  · have zz : diffTensor f 0=0 := by funext x v; simp [diffTensor,metricTensor]
    intro x v; rw [zz,iter_zero]; rfl
  · intro e x hx v; apply iter_zero_on (f:=f) e _ j hx v
    intro z hz v; simp [diffTensor,metric_off hz]


end ComparisonH2

namespace ComparisonH2Template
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
end ComparisonH2Template

namespace ComparisonH2
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff
theorem geo_split {p q : E} (one : 0<hd p q) (t : ℝ) :
    let μ := sinh t/sinh (hd p q)
    geodesic p q t=(sinh (hd p q-t)/sinh (hd p q)) • p+μ • q := by
  let L := hd p q
  let μ := sinh t/sinh L
  have hL : 0<sinh L := sinh_pos_iff.mpr one
  have re : ray (tangent p q) t=μ • boost p q := by simp only [ray,tangent,μ,L,smul_smul,div_eq_mul_inv]
  have inv := boost_inverse p q
  conv at inv => lhs; rw [boost]
  rw [time_neg,inner_neg_left,smul_neg,time_boost,←cosh_hd] at inv
  dsimp only
  unfold geodesic
  conv_lhs => rw [boost]
  rw [time_neg,time_ray (tan_unit one),re,inner_neg_left,real_inner_smul_right,smul_neg]
  change _ = (sinh (L-t)/sinh L) • p+μ • q
  conv_rhs => rhs; rw [←inv]
  change _= (sinh (L-t)/sinh L) • p + μ • (boost p q + -((-⟪p,boost p q⟫/(time p+1)-cosh L) • p))
  rw [sinh_sub,sub_div,mul_div_cancel_left₀ _ hL.ne',show cosh L*sinh t/sinh L=cosh L*μ by dsimp [μ]; ring]
  module

def leftC (p q : E) (t : ℝ) := sinh (hd p q-t)/sinh (hd p q)
def rightC (p q : E) (t : ℝ) := sinh t/sinh (hd p q)

theorem time_geo {p q : E} (pos : 0<hd p q) (t : ℝ) :
    time (geodesic p q t)=leftC p q t*time p+rightC p q t*time q := by
  unfold geodesic; rw [time_boost]
  unfold lorentz
  rw [time_neg,time_ray (tan_unit pos),inner_neg_left]
  simp only [ray,tangent,real_inner_smul_right,sub_neg_eq_add]
  have b : ⟪p,boost p q⟫=time q-time p*cosh (hd p q) := by
    have a := time_boost (-p) (boost p q)
    rw [boost_inverse,lorentz,time_neg,time_boost,inner_neg_left,←cosh_hd] at a
    linarith
  rw [b]
  dsimp [leftC,rightC];rw [sinh_sub]
  field_simp [(sinh_pos_iff.mpr pos).ne'];ring

def klein (x : E) := (2/time x) • x
def lift (z : E) := (sqrt (4-‖z‖^2))⁻¹ • z

theorem klein_cont : Continuous klein := (continuous_const.div time_cont (fun x=>(time_pos x).ne')).smul continuous_id

theorem lift_time {z : E} (h : ‖z‖≤1) : time (lift z)=2/sqrt (4-‖z‖^2) := by
  have r : 0<4-‖z‖^2 := by nlinarith [norm_nonneg z]
  have s := sqrt_pos.mpr r
  apply (sq_eq_sq₀ (time_pos _).le (div_pos (by norm_num) s).le).mp
  rw [time_sq,lift,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s)]
  field_simp [s.ne']; nlinarith [sq_sqrt r.le]

theorem lift_klein {z : E} (h : ‖z‖≤1) : klein (lift z)=z := by
  have r : 0<4-‖z‖^2 := by nlinarith [norm_nonneg z]
  have s := sqrt_pos.mpr r
  rw [klein,lift_time h,lift,smul_smul]
  field_simp [s.ne']; simp

def θ (p q : E) (t : ℝ) := rightC p q t*time q/time (geodesic p q t)
theorem theta_cont (p q : E) : Continuous (θ p q) := by
  unfold θ rightC
  exact ((continuous_sinh.div_const _).mul_const _).div (time_cont.comp (geo_cont p q)) (fun t=>(time_pos _).ne')
theorem theta_zero (p q : E) : θ p q 0=0 := by simp [θ,rightC]
theorem theta_end {p q : E} (pos : 0<hd p q) : θ p q (hd p q)=1 := by
  simp [θ,rightC,geo_end pos,(sinh_pos_iff.mpr pos).ne',(time_pos q).ne']
theorem theta_bounds {p q : E} (pos : 0<hd p q) {t : ℝ} (ht : t∈Icc 0 (hd p q)) : θ p q t∈Icc 0 1 := by
  have va : 0≤leftC p q t := div_nonneg (sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)) (sinh_pos_iff.mpr pos).le
  have vb : 0≤rightC p q t := div_nonneg (sinh_nonneg_iff.mpr ht.1) (sinh_pos_iff.mpr pos).le
  constructor
  · exact div_nonneg (mul_nonneg vb (time_pos q).le) (time_pos _).le
  · change rightC p q t*time q/time (geodesic p q t)≤1
    rw [div_le_one (time_pos _),time_geo pos];linarith [mul_nonneg va (time_pos p).le]

theorem klein_geo {p q : E} (pos : 0<hd p q) (t : ℝ) :
    klein (geodesic p q t)=(1-θ p q t) • klein p+θ p q t • klein q := by
  let a:=leftC p q t;let b:=rightC p q t;let d:=time (geodesic p q t)
  have dp : d≠0 := (time_pos _).ne'
  have sum : d=a*time p+b*time q := time_geo pos _
  have sp : geodesic p q t=a • p+b • q := geo_split pos _
  change (2/d) • (geodesic p q t)=(1-b*time q/d) • ((2/time p) • p)+(b*time q/d) • ((2/time q) • q)
  rw [sp,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 1 <;> congr 1 <;> field_simp [dp,(time_pos p).ne',(time_pos q).ne'] <;> nlinarith

theorem lor_geo {p q : E} (pos : 0<hd p q) (s : ℝ) (z : E) :
    lorentz (geodesic p q s) z=leftC p q s*lorentz p z+rightC p q s*lorentz q z := by
  unfold lorentz;rw [time_geo pos,geo_split pos]
  simp only [inner_add_left,real_inner_smul_left,leftC,rightC];ring

theorem center_parameter {p q : E} (pos : 0<hd p q) :
    ∃ s : ℝ,0<s ∧ s<hd p q ∧ θ p q s=1/2 := by
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc pos.le (theta_cont p q).continuousOn
    (show (1/2:ℝ)∈Icc (θ p q 0) (θ p q (hd p q)) by rw [theta_zero,theta_end pos];norm_num)
  refine ⟨s,lt_of_le_of_ne hs.1 (fun z=>?_),lt_of_le_of_ne hs.2 (fun z=>?_),eq⟩
  · rw [←z,theta_zero] at eq;norm_num at eq
  · rw [z,theta_end pos] at eq;norm_num at eq

end ComparisonH2

namespace ComparisonH2
open Real Set Filter Metric
open scoped Topology RealInnerProductSpace

/-- A continuous positive bump at any interior point of a hyperbolic geodesic gives a
uniformly positive excess in path cost even when the infimum need not be attained. -/
theorem strict_barrier {p q : E} {s : ℝ} (sp : 0<s) (sq : s<hd p q)
    {w : E→ℝ} (wc : Continuous w) (w1 : ∀ z,1≤w z) (rise : 1<w (geodesic p q s)) :
    hd p q < deformed w p q := by
  let L := hd p q
  have Lp : 0<L := sp.trans sq
  let m := geodesic p q s
  let a := leftC p q s
  let b := rightC p q s
  have ap : 0<a := div_pos (sinh_pos_iff.mpr (sub_pos.mpr sq)) (sinh_pos_iff.mpr Lp)
  have bp : 0<b := div_pos (sinh_pos_iff.mpr sp) (sinh_pos_iff.mpr Lp)
  have ps : hd p m=s := by
    have e:=geo_dist (p:=p) (q:=q) Lp 0 s
    simpa [geo_zero,m,abs_of_pos sp] using e
  have qs : hd q m=L-s := by
    have e:=geo_dist (p:=p) (q:=q) Lp L s
    rw [show geodesic p q L=q from geo_end Lp,abs_of_nonneg (sub_nonneg.mpr sq.le)] at e
    exact e
  have idc (z : E) : cosh (hd m z)=a*cosh (hd p z)+b*cosh (hd q z) := by
    simpa only [cosh_hd] using lor_geo Lp s z
  have base := idc m
  rw [hd_self,cosh_zero,ps,qs] at base
  let c := (w m-1)/2
  have cp : 0<c := by dsimp [c,m];linarith
  obtain ⟨δ,δp,weight_near⟩ := nearby_weight wc m cp
  have init : a*cosh (s+2*0)+b*cosh (L-s+2*0)<cosh δ := by
    simp only [mul_zero,add_zero,←base];exact one_lt_cosh.mpr δp.ne'
  have bound : ∀ᶠ h in 𝓝 (0:ℝ),a*cosh (s+2*h)+b*cosh (L-s+2*h)<cosh δ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds init
  have ranges : ∀ᶠ h in 𝓝[>] (0:ℝ),h∈Ioo 0 (min s (L-s)) := Ioo_mem_nhdsGT (lt_min sp (sub_pos.mpr sq))
  obtain ⟨h,hr,he⟩ := (ranges.and (bound.filter_mono nhdsWithin_le_nhds)).exists
  have hpos := hr.1
  have hs : h<s := hr.2.trans_le (min_le_left ..)
  have hl : h<L-s := hr.2.trans_le (min_le_right ..)
  let d := min h (c*h)
  have dp : 0<d := lt_min hpos (mul_pos cp hpos)
  have dh : d≤h := min_le_left ..;have dc : d≤c*h := min_le_right ..
  apply (lt_add_of_pos_right L dp).trans_le (le_csInf (lengths_ne _ _ _) ?_)
  rintro _ ⟨T,γ,adm,rfl⟩
  have T0 := baseline adm
  have ct := wc.comp adm.continuous
  have lower := lower_integral ct adm.nonneg (fun t _=>w1 (γ t))
  by_contra! bad
  change (∫t in (0:ℝ)..T,w (γ t))<L+d at bad
  have upper : T<L+d := by simpa using lower.trans_lt bad
  let u := s-h
  let v := s+h
  have U : 0≤u := by dsimp [u];linarith
  have V : v≤T := by change L≤T at T0; dsimp [v];linarith
  have uv : u≤v := by dsimp [u,v];linarith
  have bonus (t : ℝ) (ht : t∈Icc u v) : 1+c≤w (γ t) := by
    have inside : t∈Icc (0:ℝ) T := ⟨U.trans ht.1,ht.2.trans V⟩
    have A := adm.speed_le_one 0 ⟨le_rfl,adm.nonneg⟩ t inside inside.1
    have B := adm.speed_le_one t inside T ⟨adm.nonneg,le_rfl⟩ inside.2
    rw [adm.start_eq,sub_zero] at A;rw [adm.finish_eq,hd_symm] at B
    have a' : hd p (γ t)≤s+2*h := by dsimp [v] at ht;linarith [ht.2]
    have b' : hd q (γ t)≤L-s+2*h := by dsimp [u] at ht;linarith [ht.1]
    have ac := cosh_le_cosh.mpr (show |hd p (γ t)|≤|s+2*h| by rw [abs_of_nonneg (hd_nonneg _ _),abs_of_nonneg (by linarith)];exact a')
    have bc := cosh_le_cosh.mpr (show |hd q (γ t)|≤|L-s+2*h| by rw [abs_of_nonneg (hd_nonneg _ _),abs_of_nonneg (by linarith)];exact b')
    have H : cosh (hd m (γ t))<cosh δ := by rw [idc];exact (add_le_add (mul_le_mul_of_nonneg_left ac ap.le) (mul_le_mul_of_nonneg_left bc bp.le)).trans_lt he
    have D : hd m (γ t)<δ := by simpa only [abs_of_nonneg (hd_nonneg _ _),abs_of_pos δp] using cosh_lt_cosh.mp H
    have near := (abs_lt.mp (weight_near _ D)).1
    dsimp [c] at *;linarith
  have A := lower_integral ct U (fun t _=>w1 (γ t))
  have B := lower_integral ct uv bonus
  have C := lower_integral ct V (fun t _=>w1 (γ t))
  have eq1 := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (ct.intervalIntegrable (0:ℝ) u) (ct.intervalIntegrable u v)
  have eq2 := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (ct.intervalIntegrable (0:ℝ) v) (ct.intervalIntegrable v T)
  dsimp [u,v,Function.comp] at A B C eq1 eq2
  nlinarith

end ComparisonH2

namespace ComparisonH2
open Real Set Metric Filter Function
open scoped RealInnerProductSpace Topology ContDiff
open ComparisonH2Template (Index Pair Label tag)
def probe (i : Index) := lift (ComparisonH2Template.point i)
def site (j : Index) (b : Bool) := lift (ComparisonH2Template.site j b)
theorem kl_probe (i : Index) : klein (probe i)=ComparisonH2Template.point i := lift_klein (ComparisonH2Template.norm_point _)
theorem kl_site (j : Index) (b : Bool) : klein (site j b)=ComparisonH2Template.site j b := lift_klein (ComparisonH2Template.norm_site _ _)
def length (p : Pair) := hd (probe p.1.1) (site p.1.2 p.2)
def arc (p : Pair) := geodesic (probe p.1.1) (site p.1.2 p.2)

theorem length_positive (p : Pair) : 0<length p := by
  apply lt_of_le_of_ne (hd_nonneg _ _)
  intro h
  have eq := (hd_zero_iff _ _).mp h.symm
  have e := congrArg klein eq
  rw [kl_probe,kl_site] at e
  have hi := congrArg Complex.im e
  cases b : p.2 <;> norm_num [ComparisonH2Template.point,ComparisonH2Template.site,ComparisonH2Template.side,b] at hi

theorem arc_chart (p : Pair) (t : ℝ) :
    klein (arc p t)=ComparisonH2Template.chord p (θ (probe p.1.1) (site p.1.2 p.2) t) := by
  rw [arc,klein_geo (length_positive p),kl_probe,kl_site];rfl

theorem lift_reflect (z : ℂ) : lift (Complex.conjLIE z)=Complex.conjLIE (lift z) := by simp [lift]
theorem hd_reflect (p q : ℂ) : hd (Complex.conjLIE p) (Complex.conjLIE q)=hd p q := by simp [hd,lorentz,time]
theorem reflect_probe (i : Index) : Complex.conjLIE (probe i)=probe i := by
  rw [probe,←lift_reflect];congr 1;apply Complex.ext <;> simp [ComparisonH2Template.point]
theorem reflect_site (j : Index) : Complex.conjLIE (site j true)=site j false := by
  rw [site,←lift_reflect];congr 1;apply Complex.ext <;> norm_num [ComparisonH2Template.site,ComparisonH2Template.side]
theorem reflected (i j : Index) : hd (probe i) (site j false)=hd (probe i) (site j true) := by
  simpa only [reflect_probe,reflect_site] using hd_reflect (probe i) (site j true)

theorem compact_chart_bound {x : E} (h : ‖klein x‖<3/2) : ‖x‖≤2 := by
  rw [klein,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) (time_pos x))] at h
  have z : 2*‖x‖<3/2*time x := by
    calc _ = (2/time x*‖x‖)*time x := by field_simp [(time_pos x).ne']
         _ < _ := mul_lt_mul_of_pos_right h (time_pos x)
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg x,time_pos x] : -(3/2*time x)<2*‖x‖) z,time_sq x,norm_nonneg x]

theorem bump_field (D : Set Label) : ∃ f : E→ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ x,0≤f x) ∧ (∀ p∈D,∃ t,0<t ∧ t<length (tag p) ∧ 0<f (arc (tag p) t)) ∧
    ∀ p∉D,∀ t∈Icc 0 (length (tag p)),f (arc (tag p) t)=0 := by
  let G := klein ⁻¹' (ComparisonH2Template.ink D ∩ ball 0 (3/2))
  have op : IsOpen G := ((ComparisonH2Template.ink_open D).inter isOpen_ball).preimage klein_cont
  obtain ⟨f,hf,sm,unit⟩ := op.exists_contDiff_support_eq (n:=⊤)
  have co : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:E) 2) (by
      intro x hx
      rw [hf] at hx
      exact (mem_closedBall_zero_iff.mpr (compact_chart_bound (by simpa using hx.2))))
  refine ⟨f,sm,co,fun x=>(unit (mem_range_self x)).1,?_,?_⟩
  · intro p hp
    obtain ⟨t,lo,hi,eq⟩ := center_parameter (length_positive (tag p))
    refine ⟨t,lo,hi,?_⟩
    have nz : arc (tag p) t∈support f := by
      rw [hf]
      change klein (arc (tag p) t)∈ComparisonH2Template.ink D ∩ ball 0 (3/2)
      rw [arc_chart,eq]
      exact ⟨ComparisonH2Template.ink_mid D hp,by simpa using
        (ComparisonH2Template.norm_chord (tag p) (show (1/2:ℝ)∈Icc 0 1 by norm_num)).trans_lt (show (1:ℝ)<3/2 by norm_num)⟩
    exact lt_of_le_of_ne (unit (mem_range_self _)).1 nz.symm
  · intro p hp t ht
    by_contra z
    have bel : arc (tag p) t∈support f := z
    rw [hf] at bel
    have bad : klein (arc (tag p) t)∈ComparisonH2Template.ink D := bel.1
    rw [arc_chart] at bad
    have clear := ComparisonH2Template.clear_chord D hp (theta_bounds (length_positive _) ht)
    let x := ComparisonH2Template.chord (tag p) (θ (probe (tag p).1.1) (site (tag p).1.2 (tag p).2) t)
    have u : infDist x (ComparisonH2Template.strands D) < infDist x (ComparisonH2Template.marked D) := clear
    have v : infDist x (ComparisonH2Template.marked D) < infDist x (ComparisonH2Template.strands D) := bad.1
    exact u.not_gt v

end ComparisonH2

namespace ComparisonH2
open Real Set Metric Filter
open scoped Topology ContDiff
open ComparisonH2Template (Index Pair Label tag)
def penalty : Set Label := {p | if p.2 then p.1.1∉(Encodable.decode (α:=Finset ℕ) p.1.2).getD ∅
                                else p.1.1∈(Encodable.decode (α:=Finset ℕ) p.1.2).getD ∅}

/-- In the global hyperboloid chart of H² the conformal tensor is unchanged off a compact
set. The distance in each comparison is its genuine piecewise C¹ Riemannian path distance. -/
theorem hyperbolic_plane_comparisons (k : ℕ) {η : ℝ} (pos : 0<η) :
    ∃ f : ℂ→ℝ,∃ e : ℝ,0<e ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x,0≤f x) ∧
    (∀ x∉tsupport f,∀ u v,metricTensor f e x u v=g x u v) ∧
    (∃ b : Fin (k+1)→ℝ, (∑ j,b j)<η ∧ ∀ j x v,BaseUnit x v → |metricJet f e j.val x v|≤b j) ∧
    (∀ s : ℕ→ℂ,(∀ δ : ℝ,0<δ → ∃ N,∀ i≥N,∀ j≥N,riemannianDist f e (s i) (s j)<δ) →
      ∃ y,∀ δ : ℝ,0<δ → ∃ N,∀ n≥N,riemannianDist f e (s n) y<δ) ∧
    ∀ n (S : Finset (Fin n)),∃ a b : ℂ,∀ i : Fin n,
      (i∈S → riemannianDist f e (probe (i.val:Index)) a < riemannianDist f e (probe (i.val:Index)) b) ∧
      (i∉S → riemannianDist f e (probe (i.val:Index)) b < riemannianDist f e (probe (i.val:Index)) a) := by
  obtain ⟨f,hf,co,nn,rise,flat⟩ := bump_field penalty
  let σ := η/(2*((k:ℝ)+1))
  have sp : 0<σ := by dsimp [σ];positivity
  have A := Filter.eventually_all.mpr (fun j : Fin (k+1)=>small_metric hf co j.val sp)
  obtain ⟨e,ep,jets⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and
    (A.filter_mono nhdsWithin_le_nhds)).exists
  let w (x : ℂ) := exp (e*f x)
  have wc : Continuous w := continuous_exp.comp (continuous_const.mul hf.continuous)
  have w1 (x : E) : 1≤w x := one_le_exp_iff.mpr (mul_nonneg ep.le (nn x))
  have id (x y : E) : deformed w x y=riemannianDist f e x y := deformed_eq_riemannian hf co nn ep.le x y
  refine ⟨f,e,ep,hf,co,nn,fun _ hx u v=>metric_off hx e u v,
    ⟨fun _=>σ,?_,fun j x v h=>(jets j x v h).le⟩,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    dsimp [σ];field_simp [show (k:ℝ)+1≠0 by positivity];nlinarith [mul_pos pos (show 0<(k:ℝ)+1 by positivity)]
  · obtain ⟨C,bd⟩ := hf.continuous.bounded_above_of_compact_support co
    have wC (x : ℂ) : w x≤exp (e*C) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd x)) ep.le)
    simp_rw [←id]
    exact fun s => deformed_complete wc w1 wC
  · let D (p : Pair) := riemannianDist f e (probe p.1.1) (site p.1.2 p.2)
    have strict (p : Label) (h : p∈penalty) : length (tag p)<D (tag p) := by
      obtain ⟨s,h0,h1,rs⟩ := rise p h
      change _<riemannianDist f e _ _
      rw [←id]
      exact strict_barrier h0 h1 wc w1 (one_lt_exp_iff.mpr (mul_pos ep rs))
    have same (p : Label) (h : p∉penalty) : D (tag p)≤length (tag p) := by
      change riemannianDist f e _ _≤_
      rw [←id]
      apply flat_geodesic wc w1 (length_positive (tag p))
      intro t ht
      change exp (e*f (arc (tag p) t))=1
      simp [flat p h t ht]
    intro n S
    let j := Encodable.encode (S.image Fin.val)
    refine ⟨site (j:Index) true,site (j:Index) false,?_⟩
    intro i
    let q (b : Bool) : Label := ((i.val,j),b)
    have tr : q true∈penalty ↔ i∉S := by simp [q,penalty,j,Fin.val_inj]
    have fa : q false∈penalty ↔ i∈S := by simp [q,penalty,j,Fin.val_inj]
    have eq : length (tag (q false))=length (tag (q true)) := reflected _ _
    constructor
    · intro hi
      exact (same _ (fun h=>tr.mp h hi)).trans_lt (eq ▸ strict _ (fa.mpr hi))
    · intro hi
      exact (same _ (fun h=>hi (fa.mp h))).trans_lt (eq.symm ▸ strict _ (tr.mpr hi))

end ComparisonH2
