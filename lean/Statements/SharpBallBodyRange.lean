module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section

section
namespace SharpBallBody
open Real Set
/-- The power mean of order −1/b; at b=0 the limiting mean is the minimum. -/
def negativeMean (b u v x y : ℝ) := if b=0 then min x y else (u*x^(-(1/b))+v*y^(-(1/b)))^(-b)
theorem mean_pos {b u v x y : ℝ} (hu : 0<u) (hv : 0<v) (hx : 0<x) (hy : 0<y) :
    0<negativeMean b u v x y := by
  unfold negativeMean;split_ifs
  · exact lt_min hx hy
  · positivity
theorem mean_mono {b u v x y x' y' : ℝ} (hb : 0≤b) (hu : 0<u) (hv : 0<v)
    (hx : 0<x) (hy : 0<y) (a : x≤x') (c : y≤y') :
    negativeMean b u v x y ≤ negativeMean b u v x' y' := by
  unfold negativeMean;split_ifs
  · exact min_le_min a c
  · have px := hx.trans_le a
    have py := hy.trans_le c
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hb)
    exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx a (neg_nonpos.mpr (one_div_nonneg.mpr hb))) hu.le)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hy c (neg_nonpos.mpr (one_div_nonneg.mpr hb))) hv.le)
theorem mean_const_smul {b u v x y c : ℝ} (hu : 0<u) (hv : 0<v) (cx : 0<c) (hx : 0<x) (hy : 0<y) :
    negativeMean b u v (c*x) (c*y)=c*negativeMean b u v x y := by
  unfold negativeMean;split_ifs with bz
  · rw [mul_min_of_nonneg _ _ cx.le]
  · rw [Real.mul_rpow cx.le hx.le,Real.mul_rpow cx.le hy.le,mul_left_comm u,mul_left_comm v,←mul_add,
        Real.mul_rpow (rpow_nonneg cx.le _) (by positivity),←Real.rpow_mul cx.le]
    simp [bz]
    all_goals try positivity

/-- The weighted inequality underlying the negative-order Borell–Brascamp–Lieb
one-dimensional change of variables, including the minimum-mean endpoint. -/
theorem mean_jacobian {b u v x y M N : ℝ} (hb : 1≤b) (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (hx : 0<x) (hy : 0<y) (mp : 0<M) (np : 0<N) :
    negativeMean (b-1) u v M N ≤ (u*(M/x)+v*(N/y))*negativeMean b u v x y := by
  let X := x^(-(1/b))
  let Y := y^(-(1/b))
  let Z := u*X+v*Y
  have bp : 0<b := zero_lt_one.trans_le hb
  have xp : 0<X := Real.rpow_pos_of_pos hx _
  have yp : 0<Y := Real.rpow_pos_of_pos hy _
  have zp : 0<Z := add_pos (mul_pos hu xp) (mul_pos hv yp)
  have invx : X^b=x⁻¹ := by rw [show X^b=x^((-(1/b))*b) by exact (Real.rpow_mul hx.le ..).symm,show (-(1/b))*b = -1 by field_simp,Real.rpow_neg_one]
  have invy : Y^b=y⁻¹ := by rw [show Y^b=y^((-(1/b))*b) by exact (Real.rpow_mul hy.le ..).symm,show (-(1/b))*b = -1 by field_simp,Real.rpow_neg_one]
  rw [negativeMean,negativeMean,if_neg bp.ne',Real.rpow_neg zp.le,←div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos zp _)]
  change (if b-1=0 then min M N else _) * Z^b ≤ _
  simp only [div_eq_mul_inv,←invx,←invy]
  rcases hb.eq_or_lt with e|lt
  · subst b;simp only [sub_self,ite_true,rpow_one]
    change min M N*(u*X+v*Y)≤u*(M*X)+v*(N*Y)
    have a := mul_le_mul_of_nonneg_right (min_le_left M N) (mul_nonneg hu.le xp.le)
    have c := mul_le_mul_of_nonneg_right (min_le_right M N) (mul_nonneg hv.le yp.le)
    linarith only [a,c]
  · let p := b-1
    let A := M^(-(1/p))
    let B := N^(-(1/p))
    let W := u*A+v*B
    have pp : 0<p := sub_pos.mpr lt
    have ap : 0<A := rpow_pos_of_pos mp _
    have bp' : 0<B := rpow_pos_of_pos np _
    have wp : 0<W := add_pos (mul_pos hu ap) (mul_pos hv bp')
    have wsum : u*A/W+v*B/W=1 := by dsimp [W];field_simp
    have J := (convexOn_rpow hb).2 (show 0≤X/A by positivity) (show 0≤Y/B by positivity)
      (show 0≤u*A/W by positivity) (show 0≤v*B/W by positivity) wsum
    simp only [smul_eq_mul] at J
    have avg : u*A/W*(X/A)+v*B/W*(Y/B)=Z/W := by dsimp [Z];field_simp
    rw [avg,Real.div_rpow zp.le wp.le,Real.div_rpow xp.le ap.le,Real.div_rpow yp.le bp'.le] at J
    have aux {T : ℝ} (tp : 0<T) : T^(-(1/p))/(T^(-(1/p)))^b=T := by
      rw [←Real.rpow_mul tp.le,←Real.rpow_sub tp,show -(1/p)-(-(1/p))*b=1 by dsimp [p];field_simp;ring,Real.rpow_one]
    have rA : A/A^b=M := aux mp
    have rB : B/B^b=N := aux np
    have w : W^(-p)*W^b=W := by rw [←rpow_add wp,show -p+b=1 by dsimp [p];ring,rpow_one]
    rw [if_neg pp.ne']
    change W^(-p)*Z^b ≤ _
    calc
      _ = W*(Z^b/W^b) := by rw [(eq_div_iff (rpow_pos_of_pos wp b).ne').mpr w];ring
      _ ≤ W*(u*A/W*(X^b/A^b)+v*B/W*(Y^b/B^b)) := mul_le_mul_of_nonneg_left J wp.le
      _ = _ := by rw [←rA,←rB];field_simp
end SharpBallBody
end

section
namespace SharpBallBody
open Set MeasureTheory Real Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cutNear (A : Set E) (ε : ℝ) (x : E) := max 0 (min 1 (2-infDist x A/ε))
theorem cut_bounds (A : Set E) (ε : ℝ) (x) : 0≤cutNear A ε x ∧ cutNear A ε x≤1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
theorem cut_cont (A : Set E) (ε : ℝ) : Continuous (cutNear A ε) := by
  unfold cutNear;fun_prop (disch := exact continuous_infDist_pt)
theorem cut_one {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : infDist x A≤ε) : cutNear A ε x=1 := by
  have := (div_le_one ep).mpr hx
  rw [cutNear,min_eq_left (by linarith),max_eq_right zero_le_one]
theorem cut_mem {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : x∈A) : cutNear A ε x=1 :=
  cut_one ep ((infDist_zero_of_mem hx).trans_le ep.le)
theorem cut_nonzero {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : 0<cutNear A ε x) : infDist x A<2*ε := by
  unfold cutNear at hx
  have h := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
  exact (div_lt_iff₀ ep).mp (by linarith [h.trans_le (min_le_right ..)])
theorem cut_zero {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : 2*ε ≤ infDist x A) : cutNear A ε x=0 := by
  exact le_antisymm (le_of_not_gt (fun h => hx.not_gt (cut_nonzero ep h))) (cut_bounds ..).1
theorem mean_one_sided {B u v a b : ℝ} (bp : 0<B) (hu : 0<u) (hv : 0<v) (ap : 0<a) (bpos : 0<b) :
    negativeMean B u v a b≤u^(-B)*a ∧ negativeMean B u v a b≤v^(-B)*b := by
  rw [negativeMean,if_neg bp.ne']
  have id {w t : ℝ} (wp : 0<w) (tp : 0<t) :
      (w*t^(-(1/B)))^(-B)=w^(-B)*t := by
    rw [mul_rpow wp.le (rpow_nonneg tp.le _),←rpow_mul tp.le,show -(1/B)*(-B)=1 by field_simp,rpow_one]
  exact ⟨(rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr bp.le)).trans_eq (id hu ap),
    (rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (by positivity)) (neg_nonpos.mpr bp.le)).trans_eq (id hv bpos)⟩

def paddedInput (w : E→ℝ) (A : Set E) (ε : ℝ) (x : E) := max ε (w x*cutNear A ε x)
def paddedOutput (w : E→ℝ) (C : Set E) (ε T : ℝ) (z : E) := w z*cutNear C (2*ε) z+ε*T
theorem padded_cross {B u v ε : ℝ} (bp : 0<B) (hu : 0<u) (hv : 0<v) (uv : u+v=1) (ep : 0<ε)
    {A D C : Set E} (ha : A.Nonempty) (hd : D.Nonempty)
    (mix : ∀ x∈A,∀ y∈D,u • x+v • y∈C) {w : E→ℝ} (wp : ∀ x,0<w x)
    (conc : ∀ x y,negativeMean B u v (w x) (w y)≤w (u • x+v • y)) (x y : E) :
    negativeMean B u v (paddedInput w A ε x) (paddedInput w D ε y)≤
    paddedOutput w C ε (1+u^(-B)+v^(-B)) (u • x+v • y) := by
  let F := paddedInput w A ε x
  let G := paddedInput w D ε y
  let z := u • x+v • y
  have fp : 0<F := ep.trans_le (le_max_left ..)
  have gp : 0<G := ep.trans_le (le_max_left ..)
  have T : 0<1+u^(-B)+v^(-B) := by positivity
  have nn := mul_nonneg (wp z).le (cut_bounds C (2*ε) z).1
  have small := mean_one_sided bp hu hv fp gp
  by_cases fx : w x*cutNear A ε x≤ε
  · have e : F=ε := max_eq_left fx
    change _≤w z*cutNear C (2*ε) z+ε*(1+u^(-B)+v^(-B))
    change negativeMean B u v F G≤_
    apply small.1.trans
    rw [e]
    nlinarith only [nn,ep.le,mul_nonneg ep.le (rpow_pos_of_pos hv (-B)).le]
  by_cases gy : w y*cutNear D ε y≤ε
  · have e : G=ε := max_eq_left gy
    change _≤w z*cutNear C (2*ε) z+ε*(1+u^(-B)+v^(-B))
    change negativeMean B u v F G≤_
    apply small.2.trans
    rw [e]
    nlinarith only [nn,ep.le,mul_nonneg ep.le (rpow_pos_of_pos hu (-B)).le]
  have px := cut_nonzero ep (pos_of_mul_pos_right (ep.trans (lt_of_not_ge fx)) (wp x).le)
  have py := cut_nonzero ep (pos_of_mul_pos_right (ep.trans (lt_of_not_ge gy)) (wp y).le)
  obtain ⟨a,aa,ax⟩ := (infDist_lt_iff ha).mp px
  obtain ⟨d,dd,dy⟩ := (infDist_lt_iff hd).mp py
  have dz : infDist z C≤2*ε := by
    apply (infDist_le_dist_of_mem (mix a aa d dd)).trans
    apply (dist_add_add_le ..).trans
    rw [dist_smul₀,dist_smul₀,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hv]
    nlinarith only [mul_le_mul_of_nonneg_left ax.le hu.le,mul_le_mul_of_nonneg_left dy.le hv.le,congrArg (fun x : ℝ => x*(2*ε)) uv]
  have leF : F≤w x := by
    rw [show F=w x*cutNear A ε x from max_eq_right (le_of_not_ge fx)]
    exact mul_le_of_le_one_right (wp _).le (cut_bounds ..).2
  have leG : G≤w y := by
    rw [show G=w y*cutNear D ε y from max_eq_right (le_of_not_ge gy)]
    exact mul_le_of_le_one_right (wp _).le (cut_bounds ..).2
  change _≤w z*cutNear C (2*ε) z+_
  rw [cut_one (by positivity) dz,mul_one]
  exact ((mean_mono bp.le hu hv fp gp leF leG).trans (conc x y)).trans (le_add_of_nonneg_right (mul_nonneg ep.le T.le))
end SharpBallBody
end

section
namespace SharpBallBody
open Set MeasureTheory Real Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)]

def boxIntegralBound (Q : Set E) (B b u v : ℝ) := ∀ f g h : E→ℝ,
  Continuous f → Continuous g → Continuous h → (∀ x,0<f x) → (∀ x,0<g x) → (∀ x,0<h x) →
  (∀ x∈Q,∀ y∈Q,negativeMean B u v (f x) (g y)≤h (u • x+v • y)) →
  negativeMean b u v (∫ x in Q,f x) (∫ x in Q,g x)≤∫ x in Q,h x

theorem compact_weighted_mean {Q A D C : Set E} (cq : IsCompact Q) (ca : IsCompact A) (cd : IsCompact D)
    (cc : IsCompact C) (aq : A⊆Q) (dq : D⊆Q) (cq' : C⊆Q) {B b u v : ℝ} (bp : 0<B) (bn : 0≤b)
    (hu : 0<u) (hv : 0<v) (uv : u+v=1) (I : boxIntegralBound Q B b u v)
    (w : E→ℝ) (cw : Continuous w) (wp : ∀ x,0<w x)
    (conc : ∀ x y,negativeMean B u v (w x) (w y)≤w (u • x+v • y))
    (ma : 0<∫ x in A,w x) (md : 0<∫ x in D,w x) (mix : ∀ x∈A,∀ y∈D,u • x+v • y∈C) :
    negativeMean b u v (∫ x in A,w x) (∫ x in D,w x)≤∫ x in C,w x := by
  have ha : A.Nonempty := nonempty_iff_ne_empty.mpr (fun eq => by simp [eq] at ma)
  have hd : D.Nonempty := nonempty_iff_ne_empty.mpr (fun eq => by simp [eq] at md)
  have hc : C.Nonempty := ⟨_,mix _ ha.choose_spec _ hd.choose_spec⟩
  let T : ℝ := 1+u^(-B)+v^(-B)
  have tp : 0<T := by dsimp [T];positivity
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have ep (n) : 0<ε n := by dsimp [ε];positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have low {S : Set E} (cs : IsCompact S) (sq : S⊆Q) (n : ℕ) :
      (∫ x in S,w x) ≤ ∫ x in Q,paddedInput w S (ε n) x := by
    let f := paddedInput w S (ε n)
    have cf : Continuous f := continuous_const.max (cw.mul (cut_cont S _))
    have i := cf.continuousOn.integrableOn_compact (μ:=volume) cq
    have p (x) : 0≤f x := (ep n).le.trans (le_max_left ..)
    have m := setIntegral_mono_on (μ:=volume) (s:=S) (cw.continuousOn.integrableOn_compact cs) (i.mono_set sq) cs.measurableSet
      (fun x hx => by change w x≤max _ (w x*cutNear S (ε n) x);rw [cut_mem (ep n) hx,mul_one];exact le_max_right ..)
    exact m.trans (setIntegral_mono_set i (.of_forall p) (.of_forall sq))
  let H (n : ℕ) := paddedOutput w C (ε n) T
  have cH (n) : Continuous (H n) := (cw.mul (cut_cont C _)).add continuous_const
  have pH (n x) : 0<H n x := add_pos_of_nonneg_of_pos (mul_nonneg (wp x).le (cut_bounds ..).1) (mul_pos (ep n) tp)
  have est (n) : negativeMean b u v (∫ x in A,w x) (∫ x in D,w x)≤∫ x in Q,H n x := by
    refine (mean_mono bn hu hv ma md (low ca aq n) (low cd dq n)).trans ?_
    apply I (paddedInput w A (ε n)) (paddedInput w D (ε n)) (H n)
      (continuous_const.max (cw.mul (cut_cont ..))) (continuous_const.max (cw.mul (cut_cont ..))) (cH _) (fun _ => (ep n).trans_le (le_max_left ..)) (fun _ => (ep n).trans_le (le_max_left ..)) (pH _)
    exact fun x _ y _ => padded_cross bp hu hv uv (ep n) ha hd mix wp conc x y
  have limit : Tendsto (fun n => ∫ x in Q,H n x) atTop (𝓝 (∫ x in Q,C.indicator w x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : E => w x+T)
    · exact fun n => (cH n).aestronglyMeasurable
    · exact (cw.add continuous_const).continuousOn.integrableOn_compact cq
    · intro n;apply ae_of_all;intro x
      rw [Real.norm_of_nonneg (pH n x).le]
      have small : ε n≤1 := by dsimp [ε];apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
      exact add_le_add (mul_le_of_le_one_right (wp _).le (cut_bounds ..).2) (mul_le_of_le_one_left tp.le small)
    · apply ae_of_all;intro x
      have point : Tendsto (fun n => cutNear C (2*ε n) x) atTop (𝓝 (C.indicator (fun _ => (1:ℝ)) x)) := by
        by_cases hx : x∈C
        · rw [Set.indicator_of_mem hx]
          exact tendsto_const_nhds.congr (fun n => (cut_mem (show 0<2*ε n by positivity) hx).symm)
        · rw [Set.indicator_of_notMem hx]
          apply tendsto_const_nhds.congr'
          have near := (lim.const_mul 4).eventually_lt_const (by simpa using (cc.isClosed.notMem_iff_infDist_pos hc).mp hx)
          filter_upwards [near] with n hn
          exact (cut_zero (show 0<2*ε n by positivity) (by linarith)).symm
      have res := (point.const_mul (w x)).add (lim.mul_const T)
      by_cases mem : x∈C <;> simpa [H,paddedOutput,mem] using res
  have eq : (∫ x in Q,C.indicator w x)=∫ x in C,w x := by rw [setIntegral_indicator cc.measurableSet,inter_eq_right.mpr cq']
  rw [←eq]
  exact ge_of_tendsto limit (Eventually.of_forall est)
end SharpBallBody
end

section
namespace RadiusSections
open Set MeasureTheory Real Filter Topology

theorem primitive_order {g : ℝ→ℝ} (continuous : Continuous g) {m : ℝ} (hm : 0<m) (low : ∀ x,m≤g x) (a : ℝ) :
    ∃ F : ℝ ≃o ℝ, (∀ x,F x=∫ t in a..x,g t) ∧ ∀ x,HasDerivAt F (g x) x := by
  let G:=fun x=>∫ t in a..x,g t
  have derivG (x) : HasDerivAt G (g x) x := intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable ..)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have strict:=strictMono_of_hasDerivAt_pos derivG (fun x=>hm.trans_le (low x))
  have diff (x y : ℝ) (h:x≤y) : m*(y-x)≤G y-G x := by
    have h' := intervalIntegral.integral_mono_on (μ:=volume) h (continuous_const.intervalIntegrable ..) (continuous.intervalIntegrable ..) (fun r _=>low r)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h'
    have add:=intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable (μ:=volume) a x) (continuous.intervalIntegrable (μ:=volume) x y)
    change _≤(∫ t in a..y,g t)-(∫ t in a..x,g t)
    linarith only [add,h']
  have sur : Function.Surjective G := by
    intro y
    let r:=|y|/m+1
    have pos : 0<r := by dsimp [r];positivity
    have scale : m*r=|y|+m := by dsimp [r];field_simp [hm.ne']
    have pole : G a=0 := by simp [G]
    have lo:=diff (a-r) a (by linarith)
    have hi:=diff a (a+r) (by linarith)
    have reach:=intermediate_value_Icc (f:=G) (show a-r≤a+r by linarith) (continuous_iff_continuousAt.mpr (fun x=>(derivG x).continuousAt)).continuousOn
    have h : y∈Icc (G (a-r)) (G (a+r)) := ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
    obtain ⟨x,_,hx⟩:=reach h;exact ⟨x,hx⟩
  exact ⟨strict.orderIsoOfSurjective G sur,fun _=>rfl,derivG⟩

theorem restricted_quantile {f : ℝ→ℝ} {a b : ℝ} (h : a<b) (hc : ContinuousOn f (Icc a b)) (positive : ∀ x∈Icc a b,0<f x) :
    let M:=∫ t in a..b,f t
    0<M ∧ ∃ F : ℝ→ℝ, StrictMono F ∧ ∀ s∈Ioo (0:ℝ) 1, F s∈Ioo a b ∧ HasDerivAt F (M/f (F s)) s := by
  let g:=fun x=>f (projIcc a b h.le x)
  have cg : Continuous g := hc.restrict.comp continuous_projIcc
  obtain ⟨x,hx,min⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le) hc
  obtain ⟨P,eq,der⟩:=primitive_order cg (positive x hx) (fun t=>min (projIcc a b h.le t).property) a
  have agrees {x} (hx:x∈Icc a b) : g x=f x := by simp [g,projIcc_of_mem _ hx]
  let M:=∫ t in a..b,f t
  have left:P a=0 := by simp [eq]
  have right:P b=M := by rw [eq];apply intervalIntegral.integral_congr;intro t ht;exact agrees (by simpa [uIcc_of_le h.le] using ht)
  have M0 : 0<M := by rw [←left,←right];exact P.strictMono h
  let F:=fun s : ℝ=>P.symm (s*M)
  have slope (s : ℝ) : P (F s)=s*M := P.apply_symm_apply _
  refine ⟨M0,F,fun s t h=>P.symm.strictMono (mul_lt_mul_of_pos_right h M0),?_⟩
  intro s hs
  have hab : F s∈Ioo a b := by
    constructor
    · apply P.lt_iff_lt.mp;rw [left,slope];exact mul_pos hs.1 M0
    · apply P.lt_iff_lt.mp;rw [right,slope];simpa using mul_lt_mul_of_pos_right hs.2 M0
  refine ⟨hab,?_⟩
  have d1:=der (F s)
  rw [agrees ⟨hab.1.le,hab.2.le⟩] at d1
  apply HasDerivAt.of_comp_left (f:=P) (h:=fun t:ℝ=>t*M) (P.symm.continuous.comp (continuous_id.mul continuous_const)).continuousAt d1
  · simpa using (hasDerivAt_id s).mul_const M
  · exact (positive _ ⟨hab.1.le,hab.2.le⟩).ne'
  · exact .of_forall slope

theorem prekopa_intervals {f g h : ℝ→ℝ} {a b c d u v : ℝ} (hab : a<b) (hcd : c<d)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d))
    (fp : ∀ x∈Icc a b,0<f x) (gp : ∀ x∈Icc c d,0<g x) (hi : Integrable h) (hn : ∀ x,0≤h x)
    (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (cross : ∀ x∈Ioo a b, ∀ y∈Ioo c d,(f x)^u*(g y)^v≤h (u*x+v*y)) :
    (∫ x in a..b,f x)^u*(∫ y in c..d,g y)^v≤∫ z,h z := by
  let M:=∫ x in a..b,f x
  let N:=∫ y in c..d,g y
  obtain ⟨mp,P,pmono,p⟩:=restricted_quantile hab cf fp
  obtain ⟨np,Q,qmono,q⟩:=restricted_quantile hcd cg gp
  let H:=fun s=>u*P s+v*Q s
  let D:=fun s=>u*(M/f (P s))+v*(N/g (Q s))
  have der (s : ℝ) (hs : s∈Ioo 0 1) : HasDerivWithinAt H (D s) (Ioo 0 1) s :=
    (((p s hs).2.const_mul u).add ((q s hs).2.const_mul v)).hasDerivWithinAt
  have mon : MonotoneOn H (Ioo 0 1) := fun s _ t _ st=>add_le_add (mul_le_mul_of_nonneg_left (pmono.monotone st) hu.le) (mul_le_mul_of_nonneg_left (qmono.monotone st) hv.le)
  have integrate:=integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h
  have integ:=(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h).mp hi.integrableOn
  have point (s : ℝ) (hs : s∈Ioo 0 1) : M^u*N^v≤D s*h (H s) := by
    have hp:=p s hs
    have hq:=q s hs
    have f0:=fp (P s) ⟨hp.1.1.le,hp.1.2.le⟩
    have g0:=gp (Q s) ⟨hq.1.1.le,hq.1.2.le⟩
    have am:=Real.geom_mean_le_arith_mean2_weighted hu.le hv.le (div_pos mp f0).le (div_pos np g0).le sum
    have comp:=cross _ hp.1 _ hq.1
    change _≤D s at am
    have inequality:=mul_le_mul am comp (mul_nonneg (Real.rpow_nonneg f0.le _) (Real.rpow_nonneg g0.le _)) ((by dsimp [D];positivity):0≤D s)
    rw [Real.div_rpow mp.le f0.le,Real.div_rpow np.le g0.le] at inequality
    convert inequality using 1 <;> try rfl
    dsimp only [M,N]
    field_simp [(Real.rpow_pos_of_pos f0 u).ne',(Real.rpow_pos_of_pos g0 v).ne']
  have comp:=setIntegral_mono_on (μ:=volume) (s:=Ioo 0 1) (f:=fun _=>(M^u*N^v)) (g:=fun x=>D x • h (H x))
    (integrableOn_const (by simp)) integ measurableSet_Ioo point
  simp only [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo] at comp
  simp only [smul_eq_mul] at integrate
  rw [←integrate] at comp
  apply le_trans _ (setIntegral_le_integral hi (.of_forall hn) (s:=H '' Ioo 0 1))
  simpa [smul_eq_mul] using comp

end RadiusSections
end

section
namespace SharpBallBody
open Set MeasureTheory Real Filter
theorem borell_interval {B u v a b : ℝ} (hb : 1≤B) (hu : 0<u) (hv : 0<v) (uv : u+v=1) (ab : a<b)
    (f g h : ℝ→ℝ) (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (fp : ∀ x,0<f x) (gp : ∀ x,0<g x) (hp : ∀ x,0<h x)
    (cross : ∀ x∈Icc a b,∀ y∈Icc a b,negativeMean B u v (f x) (g y)≤h (u*x+v*y)) :
    negativeMean (B-1) u v (∫ s in a..b,f s) (∫ s in a..b,g s) ≤ ∫ s in a..b,h s := by
  let M := ∫s in a..b,f s
  let N := ∫s in a..b,g s
  obtain ⟨mp,P,pmono,p⟩ := RadiusSections.restricted_quantile ab cf.continuousOn (fun x _ => fp x)
  obtain ⟨np,Q,qmono,q⟩ := RadiusSections.restricted_quantile ab cg.continuousOn (fun x _ => gp x)
  let H (s : ℝ) := u*P s+v*Q s
  let D (s : ℝ) := u*(M/f (P s))+v*(N/g (Q s))
  have der (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivWithinAt H (D s) (Ioo 0 1) s :=
    (((p s hs).2.const_mul u).add ((q s hs).2.const_mul v)).hasDerivWithinAt
  have mon : MonotoneOn H (Ioo 0 1) := fun s _ t _ st => add_le_add (mul_le_mul_of_nonneg_left (pmono.monotone st) hu.le) (mul_le_mul_of_nonneg_left (qmono.monotone st) hv.le)
  have img : H '' Ioo 0 1 ⊆ Icc a b := by
    rintro _ ⟨x,hx,rfl⟩
    exact (convex_Icc a b) (Ioo_subset_Icc_self (p x hx).1) (Ioo_subset_Icc_self (q x hx).1) hu.le hv.le uv
  have hi := ch.continuousOn.integrableOn_compact (μ:=volume) (K:=Icc a b) isCompact_Icc
  have ie := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h
  have intg := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h).mp (hi.mono_set img)
  have le (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : negativeMean (B-1) u v M N ≤ D s • h (H s) := by
    have c := cross (P s) (Ioo_subset_Icc_self (p s hs).1) (Q s) (Ioo_subset_Icc_self (q s hs).1)
    have dp : 0≤D s := add_nonneg (mul_nonneg hu.le (div_nonneg mp.le (fp _).le)) (mul_nonneg hv.le (div_nonneg np.le (gp _).le))
    exact (mean_jacobian hb hu hv uv (fp _) (gp _) mp np).trans (mul_le_mul_of_nonneg_left c dp)
  have m := setIntegral_mono_on (s:=Ioo (0:ℝ) 1) (f:=fun _ => negativeMean (B-1) u v M N)
    (integrableOn_const (by simp)) intg measurableSet_Ioo le
  simp only [setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at m
  rw [←ie] at m
  apply m.trans
  calc _ ≤ ∫ s in Icc a b,h s := setIntegral_mono_set hi (.of_forall fun z => (hp z).le) (.of_forall img)
       _ = _ := by rw [intervalIntegral.integral_of_le ab.le,integral_Icc_eq_integral_Ioc]
end SharpBallBody
end

section
namespace SharpBallBody
open Set MeasureTheory Real Filter
abbrev Grid (n : ℕ) := Fin n→ℝ
def gridBox (n : ℕ) (R : ℝ) : Set (Grid n) := univ.pi fun _ => Icc (-R) R
theorem grid_mem {n : ℕ} {R : ℝ} {z : Grid n} : z∈gridBox n R ↔ ∀ i,z i∈Icc (-R) R := by
  change (∀ i ∈ (univ : Set (Fin n)), _) ↔ _
  simp only [mem_univ,forall_const]
theorem grid_compact (n : ℕ) (R : ℝ) : IsCompact (gridBox n R) := isCompact_univ_pi (fun _ => isCompact_Icc)
theorem cons_mem {n : ℕ} {R : ℝ} {z : Grid n} {s : ℝ} (hz : z∈gridBox n R) (hs : s∈Icc (-R) R) :
    Fin.cons s z∈gridBox (n+1) R := grid_mem.mpr (fun i => Fin.cases hs (fun j => grid_mem.mp hz j) i)
theorem continuous_cons (n : ℕ) : Continuous (fun (z : Grid n × ℝ) => (Fin.cons (α:=fun _ : Fin (n+1) => ℝ) z.2 z.1 : Grid (n+1))) := by
  apply continuous_pi;intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_snd
  · exact (continuous_apply j).comp continuous_fst

def lineMass {n : ℕ} (R : ℝ) (f : Grid (n+1)→ℝ) (x : Grid n) := ∫ s in (-R)..R,f (Fin.cons s x)
theorem lineMass_cont {n : ℕ} {f : Grid (n+1)→ℝ} (R : ℝ) (hf : Continuous f) : Continuous (lineMass R f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun x t => f (Fin.cons t x)) (hf.comp (continuous_cons n)) _ _
theorem lineMass_pos {n : ℕ} {f : Grid (n+1)→ℝ} {R : ℝ} (rp : 0<R) (hf : Continuous f) (fp : ∀ x,0<f x) (z : Grid n) :
    0<lineMass R f z := by
  apply intervalIntegral.integral_pos (show -R<R by linarith)
  · exact (hf.comp ((continuous_cons n).comp (continuous_const.prodMk continuous_id))).continuousOn
  · exact fun s _ => (fp _).le
  · exact ⟨R,⟨by linarith,le_rfl⟩,fp _⟩

theorem lineMass_total {n : ℕ} {f : Grid (n+1)→ℝ} {R : ℝ} (rp : 0<R) (hf : Continuous f) :
    (∫ x in gridBox n R,lineMass R f x)=∫ y in gridBox (n+1) R,f y := by
  let μ : Measure ℝ := volume.restrict (Icc (-R) R)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have val (z : ℝ×Grid n) : e.symm z=Fin.cons z.1 z.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  have it := hf.continuousOn.integrableOn_compact (μ:=volume) (grid_compact (n+1) R)
  change Integrable f ((Measure.pi fun _ => (volume:Measure ℝ)).restrict _) at it
  rw [gridBox,Measure.restrict_pi_pi] at it
  have fInt := (mp.symm.integrable_comp_of_integrable it)
  change (∫ x, lineMass R f x ∂(Measure.pi fun _ => (volume:Measure ℝ)).restrict _) =
    ∫ x,f x ∂(Measure.pi fun _ => (volume:Measure ℝ)).restrict _
  simp only [gridBox,Measure.restrict_pi_pi]
  rw [←mp.symm.integral_comp' f]
  change _ = ∫ x, (f ∘ e.symm) x ∂μ.prod (Measure.pi fun _ : Fin n=>μ)
  rw [integral_prod_symm _ fInt]
  apply integral_congr_ae;apply ae_of_all;intro x
  rw [lineMass,intervalIntegral.integral_of_le (by linarith : -R≤R),←integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae;apply ae_of_all;intro s
  exact congrArg f (val (s,x)).symm

/-- Finite-dimensional Borell--Brascamp--Lieb on a common box for positive continuous
functions, including the limiting case b=n where the output mean is the minimum. -/
theorem borell_grid (n : ℕ) {B u v R : ℝ} (hb : (n:ℝ)≤B) (hu : 0<u) (hv : 0<v) (uv : u+v=1) (rp : 0<R)
    (f g h : Grid n→ℝ) (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (fp : ∀ x,0<f x) (gp : ∀ x,0<g x) (hp : ∀ x,0<h x)
    (cross : ∀ x∈gridBox n R,∀ y∈gridBox n R,negativeMean B u v (f x) (g y)≤h (u • x+v • y)) :
    negativeMean (B-n) u v (∫ x in gridBox n R,f x) (∫ x in gridBox n R,g x) ≤ ∫ z in gridBox n R,h z := by
  induction n generalizing B with
  | zero =>
      have all : gridBox 0 R=univ := Set.eq_univ_of_forall (fun _ => grid_mem.mpr (fun i => i.elim0))
      have z := cross 0 (all ▸ mem_univ _) 0 (all ▸ mem_univ _)
      simpa [all,Measure.volume_pi_eq_dirac (0:Grid 0)] using z
  | succ n ih =>
      have b1 : 1≤B := by push_cast at hb;linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h := ih (B:=B-1) (by push_cast at hb;linarith) (lineMass R f) (lineMass R g) (lineMass R h)
        (lineMass_cont R cf) (lineMass_cont R cg) (lineMass_cont R ch)
        (lineMass_pos rp cf fp) (lineMass_pos rp cg gp) (lineMass_pos rp ch hp) (by
          intro x hx y hy
          apply borell_interval b1 hu hv uv (by linarith : -R<R)
            (fun t => f (Fin.cons t x)) (fun t => g (Fin.cons t y)) (fun t => h (Fin.cons t (u • x+v • y)))
          · exact cf.comp ((continuous_cons _).comp (continuous_const.prodMk continuous_id))
          · exact cg.comp ((continuous_cons _).comp (continuous_const.prodMk continuous_id))
          · exact ch.comp ((continuous_cons _).comp (continuous_const.prodMk continuous_id))
          · exact fun _ => fp _
          · exact fun _ => gp _
          · exact fun _ => hp _
          · intro s hs t ht
            have mix : u • Fin.cons s x+v • Fin.cons t y=Fin.cons (u*s+v*t) (u • x+v • y) := by
              funext i;exact Fin.cases rfl (fun _ => rfl) i
            simpa only [mix] using cross _ (cons_mem hx hs) _ (cons_mem hy ht))
      rw [lineMass_total rp cf,lineMass_total rp cg,lineMass_total rp ch] at h
      simpa only [Nat.cast_succ,show B-1-(n:ℝ)=B-(n+1:ℝ) by ring] using h
end SharpBallBody
end

section
namespace SharpBallBody
open Set MeasureTheory Real Filter
open scoped Topology ENNReal
/-- Compact-set definition of κ-concavity for κ=−1/b. The endpoint b=0 is κ=−∞.
All three sets are compact; C may be the Minkowski combination itself. -/
def setwiseConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : Prop :=
  ∀ (A D C : Set E),IsCompact A → IsCompact D → IsCompact C → 0<μ.real A → 0<μ.real D →
  ∀ u v : ℝ,0<u → 0<v → u+v=1 → (∀ x∈A,∀ y∈D,u • x+v • y∈C) →
    negativeMean b u v (μ.real A) (μ.real D)≤μ.real C

/-- The same inequality for arbitrary measurable input sets and every enclosing set. -/
def borelConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : Prop :=
  ∀ (A D C : Set E),MeasurableSet A → MeasurableSet D → 0<μ.real A → 0<μ.real D →
  ∀ u v : ℝ,0<u → 0<v → u+v=1 → (∀ x∈A,∀ y∈D,u • x+v • y∈C) →
    negativeMean b u v (μ.real A) (μ.real D)≤μ.real C

theorem borel_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [Measure.InnerRegular μ] {b : ℝ} (bn : 0≤b) (hs : setwiseConcave b μ) :
    borelConcave b μ := by
  intro A D C ma md pa pd u v hu hv uv mix
  have mpos := mean_pos (b:=b) hu hv pa pd
  by_contra! bad
  let t := (1+μ.real C/negativeMean b u v (μ.real A) (μ.real D))/2
  have below : μ.real C/negativeMean b u v (μ.real A) (μ.real D)<1 := (div_lt_one mpos).mpr bad
  have tp : 0<t := by dsimp [t];positivity
  have tl : t<1 := by dsimp [t];linarith
  have close : μ.real C<t*negativeMean b u v (μ.real A) (μ.real D) := by
    apply (div_lt_iff₀ mpos).mp
    dsimp [t];linarith
  have smaller {S : Set E} (meas : MeasurableSet S) (pos : 0<μ.real S) :
      ∃ K : Set E,K⊆S ∧ IsCompact K ∧ t*μ.real S<μ.real K := by
    have ltS := mul_lt_of_lt_one_left pos tl
    have bound : ENNReal.ofReal (t*μ.real S)<μ S := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
      exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr ltS
    obtain ⟨K,sub,ck,ltK⟩ := meas.exists_lt_isCompact bound
    refine ⟨K,sub,ck,?_⟩
    have r := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ K)).mpr ltK
    rw [ENNReal.toReal_ofReal (mul_pos tp pos).le] at r
    exact r
  obtain ⟨K,ks,ck,pk⟩ := smaller ma pa
  obtain ⟨L,ls,cl,pl⟩ := smaller md pd
  let join (z : E×E) := u • z.1+v • z.2
  have cj : Continuous join := (continuous_fst.const_smul u).add (continuous_snd.const_smul v)
  let M := join '' (K ×ˢ L)
  have cm : IsCompact M := (ck.prod cl).image cj
  have comp := hs K L M ck cl cm ((mul_pos tp pa).trans pk) ((mul_pos tp pd).trans pl) u v hu hv uv
    (fun x hx y hy => ⟨(x,y),⟨hx,hy⟩,rfl⟩)
  have sub : M⊆C := by
    intro z hz
    obtain ⟨y,hy,eq⟩ := hz
    rw [←eq]
    exact mix _ (ks hy.1) _ (ls hy.2)
  have est := (mean_mono bn hu hv (mul_pos tp pa) (mul_pos tp pd) pk.le pl.le).trans (comp.trans (measureReal_mono sub))
  exact close.not_ge ((mean_const_smul hu hv tp pa pd) ▸ est)
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
def radialIntegrand (β p r : ℝ) := r^(p-1)*(1+r)^(-β)
def moment (β p R : ℝ) := p*∫ r in 0..R,radialIntegrand β p r
def value (β p R : ℝ) := (moment β p R)^(-(1/p))
theorem integrand_int {β p a b : ℝ} (hp : 1≤p) (ha : 0≤a) (hab : a≤b) : IntervalIntegrable (radialIntegrand β p) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold radialIntegrand
  apply ContinuousOn.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp)).continuousOn
  apply (continuous_const.add continuous_id).continuousOn.rpow_const
  exact fun x hx => Or.inl (by dsimp;linarith only [ha,hx.1])
theorem moment_pos {β p R : ℝ} (hp : 1≤p) (hR : 0<R) : 0<moment β p R := by
  apply mul_pos (zero_lt_one.trans_le hp)
  apply intervalIntegral.integral_pos hR
  · have h : ContinuousOn (radialIntegrand β p) (Icc 0 R) := by
      unfold radialIntegrand
      apply (Real.continuous_rpow_const (sub_nonneg.mpr hp)).continuousOn.mul
      apply (continuous_const.add continuous_id).continuousOn.rpow_const
      exact fun x hx => Or.inl (by dsimp;linarith [hx.1])
    exact h
  · exact fun x hx => mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.1] : 0≤1+x) _)
  · exact ⟨R,⟨hR.le,le_rfl⟩,mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos (by linarith : 0<1+R) _)⟩

theorem moment_growth {β p R : ℝ} (hβ : 0≤β) (hp : 1≤p) (hr : 1≤R) :
    p*3^(-β)*R^(p-β)≤moment β p (2*R)-moment β p R := by
  have rp : 0<R := zero_lt_one.trans_le hr
  have int1 := integrand_int (β:=β) hp (a:=0) le_rfl rp.le
  have int2 := integrand_int (β:=β) hp rp.le (by linarith : R≤2*R)
  have sum := intervalIntegral.integral_add_adjacent_intervals int1 int2
  let c := R^(p-1)*(3*R)^(-β)
  have pt (r : ℝ) (h : r∈Icc R (2*R)) : c≤radialIntegrand β p r := by
    apply mul_le_mul (Real.rpow_le_rpow rp.le h.1 (sub_nonneg.mpr hp))
      (Real.rpow_le_rpow_of_nonpos (by linarith [h.1]) (by linarith [h.2]) (neg_nonpos.mpr hβ)) (Real.rpow_nonneg (by positivity : 0≤3*R) _) (Real.rpow_nonneg (rp.le.trans h.1) _)
  have b := intervalIntegral.integral_mono_on (by linarith : R≤2*R) intervalIntegrable_const int2 pt
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*R-R=R by ring] at b
  have a : R*c=3^(-β)*R^(p-β) := by
    dsimp [c]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) rp.le]
    calc _ = (3:ℝ)^(-β)*(R^(1:ℝ)*R^(p-1)*R^(-β)) := by rw [Real.rpow_one];ring
         _ = _ := by rw [←Real.rpow_add rp,←Real.rpow_add rp];ring_nf
  rw [a] at b
  unfold moment
  rw [←sum]
  nlinarith only [mul_le_mul_of_nonneg_left b (zero_le_one.trans hp)]

theorem moment_upper {β p γ R : ℝ} (hβ : 0≤β) (hp : 1≤p) (hg : 0<γ) (pq : p-β≤γ) (hr : 1≤R) :
    moment β p (2*R)≤p*(1+2^γ/γ)*R^γ := by
  have rp : 0<R := zero_lt_one.trans_le hr
  have bi : (1:ℝ)≤2*R := by linarith
  have int1 := integrand_int (β:=β) hp (a:=0) le_rfl zero_le_one
  have int2 := integrand_int (β:=β) hp zero_le_one bi
  have lo := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one int1 (intervalIntegrable_const (b:=(1:ℝ)) (c:=(1:ℝ))) (fun x hx => by
    change x^(p-1)*(1+x)^(-β)≤1
    have b1 : x^(p-1)≤1 := Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hp)
    have b2 : (1+x)^(-β)≤1 := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1] : 1≤1+x) (neg_nonpos.mpr hβ)
    exact (mul_le_mul b1 b2 (Real.rpow_nonneg (by linarith [hx.1] : 0≤1+x) _) zero_le_one).trans_eq (one_mul _))
  have ci : IntervalIntegrable (fun t : ℝ => t^(γ-1)) volume 1 (2*R) :=
    (intervalIntegrable_rpow' (by linarith : -1<γ-1))
  have hi := intervalIntegral.integral_mono_on bi int2 ci (fun x hx => by
    have xp : 0<x := zero_lt_one.trans_le hx.1
    change x^(p-1)*(1+x)^(-β)≤x^(γ-1)
    calc _ ≤ x^(p-1)*x^(-β) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xp (by linarith) (neg_nonpos.mpr hβ)) (Real.rpow_nonneg xp.le _)
         _ = x^(p-1+-β) := (Real.rpow_add xp ..).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.1 (by linarith))
  rw [integral_rpow (Or.inl (by linarith : -1<γ-1)),sub_add_cancel,Real.one_rpow,Real.mul_rpow zero_le_two rp.le] at hi
  norm_num at lo
  have ub : 1≤R^γ := Real.one_le_rpow hr hg.le
  unfold moment
  rw [←intervalIntegral.integral_add_adjacent_intervals int1 int2]
  calc _ ≤ p*(1+(2^γ*R^γ-1)/γ) := mul_le_mul_of_nonneg_left (add_le_add lo hi) (zero_le_one.trans hp)
       _ ≤ _ := by
         rw [mul_assoc]
         apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hp)
         field_simp
         nlinarith only [mul_le_mul_of_nonneg_left ub hg.le,hg]

theorem inverse_tangent {q x y : ℝ} (hq : q<0) (xp : 0<x) (xy : x<y) :
    (-q)*(y-x)*y^(q-1)≤x^q-y^q := by
  let f (z : ℝ) := z^q
  let d (z : ℝ) := q*z^(q-1)
  have der (z : ℝ) (hz : z∈Icc x y) : HasDerivAt f (d z) z := Real.hasDerivAt_rpow_const (Or.inl (xp.trans_le hz.1).ne')
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f d xy (fun z hz => (der z hz).continuousAt.continuousWithinAt)
    (fun z hz => der z (Ioo_subset_Icc_self hz))
  have dec := Real.rpow_le_rpow_of_nonpos (xp.trans hz.1) hz.2.le (by linarith : q-1≤0)
  change q*z^(q-1)=(y^q-x^q)/(y-x) at h
  rw [eq_div_iff (sub_pos.mpr xy).ne'] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left dec (mul_nonneg (neg_nonneg.mpr hq.le) (sub_nonneg.mpr xy.le))]
end SharpBallBody
end

section
namespace SharpBallBody
open Real Filter
open scoped Topology
theorem cusp_exponent {β p : ℝ} (b : 0<β) (h : 0<p) (hp : β-1<p) :
    ∃ γ : ℝ,0<γ ∧ p-β≤γ ∧ 0<1+p-β+γ*(-(1/p)-1) := by
  let d := 1+1/p
  have dp : 0<d := by dsimp [d];positivity
  have v : max 0 (p-β)<(1+p-β)/d := by
    apply (lt_div_iff₀ dp).mpr
    rcases le_total (p-β) 0 with l|l
    · rw [max_eq_left l,zero_mul];linarith
    · rw [max_eq_right l]
      dsimp [d]
      field_simp
      nlinarith
  obtain ⟨γ,lo,hi⟩ := exists_between v
  refine ⟨γ,(le_max_left ..).trans_lt lo,((le_max_right ..).trans_lt lo).le,?_⟩
  have hg := (lt_div_iff₀ dp).mp hi
  dsimp [d] at hg
  linarith only [hg]

theorem cusp_growth_lower {β p γ R : ℝ} (b : 0<β) (p1 : 1≤p) (g : 0<γ) (pq : p-β≤γ) (r : 1≤R) :
    let q := -(1/p)
    let C := p*(1+2^γ/γ)
    let K := (-q)*(p*3^(-β))*C^(q-1)
    K*R^(1+p-β+γ*(q-1))≤R*(value β p R-value β p (2*R)) := by
  let q := -(1/p)
  let C := p*(1+2^γ/γ)
  have h : 0<p := zero_lt_one.trans_le p1
  have rp : 0<R := zero_lt_one.trans_le r
  have qp : q<0 := neg_lt_zero.mpr (one_div_pos.mpr h)
  have cp : 0<C := by dsimp [C];positivity
  have xp := moment_pos (β:=β) p1 rp
  have yl := moment_growth b.le p1 r
  have yu := moment_upper b.le p1 g pq r
  have pos : 0<p*3^(-β)*R^(p-β) := by positivity
  have xy : moment β p R<moment β p (2*R) := by linarith only [yl,pos]
  have way := inverse_tangent (q:=q) qp xp xy
  have rpn : 0≤R^(p-β) := (Real.rpow_pos_of_pos rp _).le
  have mlow : (C*R^γ)^(q-1)≤(moment β p (2*R))^(q-1) :=
    Real.rpow_le_rpow_of_nonpos (xp.trans xy) yu (by linarith)
  have mul := mul_le_mul yl mlow (Real.rpow_nonneg (by positivity : 0≤C*R^γ) _) (sub_nonneg.mpr xy.le)
  have id : R*(p*3^(-β)*R^(p-β)*(C*R^γ)^(q-1)) =
      (p*3^(-β))*C^(q-1)*R^(1+p-β+γ*(q-1)) := by
    rw [Real.mul_rpow cp.le (Real.rpow_nonneg rp.le _),←Real.rpow_mul rp.le]
    calc _ = (p*3^(-β))*C^(q-1)*(R^(1:ℝ)*R^(p-β)*R^(γ*(q-1))) := by rw [Real.rpow_one];ring
         _ = _ := by rw [←Real.rpow_add rp,←Real.rpow_add rp];ring_nf
  change (-q)*(p*3^(-β))*C^(q-1)*R^(1+p-β+γ*(q-1))≤R*((moment β p R)^q-(moment β p (2*R))^q)
  calc _ = (-q)*(R*(p*3^(-β)*R^(p-β)*(C*R^γ)^(q-1))) := by rw [id];ring
       _ ≤ R*((-q)*(moment β p (2*R)-moment β p R)*(moment β p (2*R))^(q-1)) := by
         calc _ ≤ (-q)*(R*((moment β p (2*R)-moment β p R)*(moment β p (2*R))^(q-1))) :=
                     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mul rp.le) (neg_nonneg.mpr qp.le)
              _ = _ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left way rp.le

/-- A single cutoff witnesses a strict oblique triangle violation for every
exponent above the claimed sharp range, including the critical moment p=β. -/
theorem tilt_exists {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ R : ℝ,1≤R ∧ value β p (2*R)+1/R<value β p R := by
  have p1 : 1≤p := by linarith
  have bp : 0<β := by linarith
  have pp : 0<p := by linarith
  obtain ⟨γ,g,pq,ee⟩ := cusp_exponent bp pp hp
  let q := -(1/p)
  let C := p*(1+2^γ/γ)
  let K := (-q)*(p*3^(-β))*C^(q-1)
  let e := 1+p-β+γ*(q-1)
  have kp : 0<K := by dsimp [K,C,q];rw [neg_neg];positivity
  have tv : Tendsto (fun x:ℝ => x^e) atTop atTop := tendsto_rpow_atTop ee
  have large := (tendsto_atTop.1 tv) (2/K)
  obtain ⟨R,r,he⟩ := (large.and (eventually_ge_atTop (1:ℝ))).exists
  have rp : 0<R := zero_lt_one.trans_le he
  have growth := cusp_growth_lower bp p1 g pq he
  change K*R^e≤R*(value β p R-value β p (2*R)) at growth
  have rr := (div_le_iff₀ kp).mp r
  refine ⟨R,he,?_⟩
  apply (lt_sub_iff_add_lt').mp
  apply (div_lt_iff₀ rp).mpr
  nlinarith only [rr,growth]
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Metric
open scoped Topology Interval
abbrev Coordinates (k : ℕ) := ℝ × (Fin (k+1) → ℝ)
def box (k : ℕ) (L : ℝ) : Set (Coordinates k) := {x | |x.1|≤L ∧ ‖x.2‖≤1}
def boxDensity {k : ℕ} (β L : ℝ) (x : Coordinates k) :=
  (box k L).indicator (fun y => (1+|y.1|)^(-β)) x

def rayIntegrand {k : ℕ} (p : ℝ) (f : Coordinates k→ℝ) (v : Coordinates k) (r : ℝ) :=
  r^(p-1)*f (r • v)
def gauge {k : ℕ} (p : ℝ) (f : Coordinates k→ℝ) (v : Coordinates k) :=
  (p*∫ r in Ioi 0,rayIntegrand p f v r)^(-(1/p))
def axis (k : ℕ) : Coordinates k := (1,0)
def lateral (k : ℕ) (R : ℝ) : Coordinates k := (0,(1/R) • (1 : Fin (k+1)→ℝ))
theorem box_closed (k : ℕ) (L : ℝ) : IsClosed (box k L) :=
  (isClosed_le continuous_fst.abs continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)
theorem cutoff_ray {k : ℕ} {β L p B : ℝ} {v : Coordinates k} (hp : 0≤B)
    (cut : ∀ r>0,r • v∈box k L ↔ r≤B) :
    (∫ r in Ioi 0,rayIntegrand p (boxDensity β L) v r)=∫ r in 0..B,r^(p-1)*(1+|r*v.1|)^(-β) := by
  let h (r : ℝ) := r^(p-1)*(1+|r*v.1|)^(-β)
  calc _ = ∫ r in Ioi 0,(Ioc 0 B).indicator h r := by
             apply setIntegral_congr_fun measurableSet_Ioi
             intro r hr
             by_cases rb : r≤B
             · rw [Set.indicator_of_mem (show r∈Ioc 0 B from ⟨hr,rb⟩)]
               simp only [rayIntegrand,boxDensity,Set.indicator_of_mem ((cut r hr).mpr rb)]
               rfl
             · rw [Set.indicator_of_notMem (fun h : r∈Ioc 0 B => rb h.2)]
               simp [rayIntegrand,boxDensity,Set.indicator_of_notMem (fun h => rb ((cut r hr).mp h))]
       _ = _ := by rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (fun _ hx => hx.1),intervalIntegral.integral_of_le hp]

theorem axis_cut (k : ℕ) {R r : ℝ} (hr : 0<r) : r • axis k∈box k (2*R) ↔ r≤2*R := by
  simp [box,axis,abs_of_pos hr]
theorem lateral_cut (k : ℕ) {R r : ℝ} (hp : 0<R) (hr : 0<r) : r • lateral k R∈box k (2*R) ↔ r≤R := by
  change |r*0|≤2*R ∧ ‖r • ((1/R) • (1 : Fin (k+1)→ℝ))‖≤1 ↔ _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos (one_div_pos.mpr hp),norm_one,mul_one]
  simp only [mul_zero,abs_zero,show 0≤2*R by positivity,true_and,mul_one_div]
  exact (div_le_one hp)
theorem tilted_cut (k : ℕ) {R r : ℝ} (hp : 0<R) (hr : 0<r) : r • (axis k+lateral k R)∈box k (2*R) ↔ r≤R := by
  change |r*(1+0)|≤2*R ∧ ‖r • ((0 : Fin (k+1)→ℝ)+(1/R) • 1)‖≤1 ↔ _
  rw [add_zero,mul_one,abs_of_pos hr,zero_add,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos (one_div_pos.mpr hp),norm_one,mul_one,mul_one_div,div_le_one hp]
  exact ⟨And.right,fun h => ⟨by linarith,h⟩⟩
theorem horizontal_gauge (k : ℕ) {β p B L : ℝ} (v : Coordinates k) (hx : v.1=1) (b : 0≤B)
    (cut : ∀ r>0,r • v∈box k L ↔ r≤B) : gauge p (boxDensity β L) v=value β p B := by
  unfold gauge value moment
  rw [cutoff_ray b cut]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b]
  intro r hr
  simp [hx,abs_of_nonneg hr.1,radialIntegrand]
theorem lateral_gauge (k : ℕ) {β p R : ℝ} (pp : 0<p) (hp : 0<R) :
    gauge p (boxDensity β (2*R)) (lateral k R)=1/R := by
  unfold gauge
  rw [cutoff_ray hp.le (fun r => lateral_cut k hp)]
  simp only [lateral,mul_zero,abs_zero,add_zero,Real.one_rpow,mul_one]
  rw [integral_rpow (Or.inl (by linarith : -1<p-1)),sub_add_cancel,Real.zero_rpow pp.ne',sub_zero,mul_div_cancel₀ _ pp.ne',
      ←Real.rpow_mul hp.le,show p*(-(1/p))= -1 by field_simp,Real.rpow_neg_one,one_div]
/-- Strict failure of the triangle inequality of the actual integral gauge
on the (k+2)-dimensional symmetric rectangular example. -/
theorem compact_violation (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ R : ℝ,1≤R ∧
      gauge p (boxDensity β (2*R)) (axis k)+gauge p (boxDensity β (2*R)) (lateral k R)<
      gauge p (boxDensity β (2*R)) (axis k+lateral k R) := by
  obtain ⟨R,r,h⟩ := tilt_exists b hp
  have rp : 0<R := zero_lt_one.trans_le r
  have pp : 0<p := by linarith
  exact ⟨R,r,by rw [horizontal_gauge k _ rfl (by positivity : 0≤2*R) (fun _ => axis_cut k),
      horizontal_gauge k _ (by simp [axis,lateral]) rp.le (fun _ => tilted_cut k rp),
      lateral_gauge k pp rp];exact h⟩
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Metric Filter
open scoped Topology
def rawPotential {k : ℕ} (x : Coordinates k) : ℝ := 1+|x.1|
theorem raw_pos {k : ℕ} (x : Coordinates k) : 0<rawPotential x := by unfold rawPotential;positivity
theorem box_inside {k : ℕ} {L : ℝ} (h : 1≤L) : closedBall (0 : Coordinates k) 1⊆box k L := by
  intro x hx
  have b : max |x.1| ‖x.2‖≤1 := by simpa [Prod.norm_def] using hx
  exact ⟨(le_max_left ..).trans (b.trans h),(le_max_right ..).trans b⟩
theorem box_outside {k : ℕ} {L : ℝ} (h : 1≤L) : box k L⊆closedBall 0 L := by
  intro x hx
  have m := max_le hx.1 (hx.2.trans h)
  simpa [Prod.norm_def] using m
theorem box_compact (k : ℕ) {L : ℝ} (h : 1≤L) : IsCompact (box k L) :=
  (isCompact_closedBall 0 L).of_isClosed_subset (box_closed ..) (box_outside h)
theorem raw_cont (k : ℕ) : Continuous (@rawPotential k) := by unfold rawPotential;fun_prop
theorem raw_convex (k : ℕ) : ConvexOn ℝ univ (@rawPotential k) := by
  have hc := ((convexOn_norm (E:=ℝ) convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ (Fin (k+1) → ℝ))).add_const 1
  convert hc using 1
  · simp
  · funext x
    change 1+|x.1|=|x.1|+1
    ring
theorem transverse_convex (k : ℕ) : ConvexOn ℝ univ (fun x : Coordinates k => ‖x.2‖) := by
  simpa [Function.comp_def] using (convexOn_norm (E:=Fin (k+1)→ℝ) convex_univ).comp_linearMap (LinearMap.snd ℝ ℝ (Fin (k+1)→ℝ))
theorem box_convex (k : ℕ) (L : ℝ) : Convex ℝ (box k L) := by
  intro x hx y hy a b ha hb hab
  have ex := (raw_convex k).2 (mem_univ x) (mem_univ y) ha hb hab
  have ey := (transverse_convex k).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [rawPotential,smul_eq_mul] at ex ey
  constructor
  · nlinarith only [ex,hab,mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb,congrArg (fun c:ℝ => c*L) hab]
  · nlinarith only [ey,hab,mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
theorem box_positive {k : ℕ} {β L : ℝ} {x : Coordinates k} (hx : x∈box k L) : 0<boxDensity β L x := by
  rw [boxDensity,indicator_of_mem hx]
  exact Real.rpow_pos_of_pos (raw_pos x) _
theorem box_nonnegative {k : ℕ} (β L : ℝ) (x : Coordinates k) : 0≤boxDensity β L x := by
  by_cases hx : x∈box k L
  · exact (box_positive hx).le
  · simp [boxDensity,indicator_of_notMem hx]
theorem box_support (k : ℕ) (β L : ℝ) : Function.support (@boxDensity k β L)=box k L := by
  ext x
  by_cases hx : x∈box k L
  · exact ⟨fun _ => hx,fun _ => (box_positive hx).ne'⟩
  · simp [Function.support,boxDensity,indicator_of_notMem hx,hx]
theorem box_even {k : ℕ} (β L : ℝ) (x : Coordinates k) : boxDensity β L (-x)=boxDensity β L x := by
  have h : -x∈box k L ↔ x∈box k L := by simp [box]
  by_cases hx : x∈box k L
  · simp [boxDensity,hx,h.mpr hx]
  · simp [boxDensity,hx,mt h.mp hx]
theorem box_measure (k : ℕ) (β L : ℝ) : Measurable (@boxDensity k β L) :=
  (((raw_cont k).measurable).pow measurable_const).indicator (box_closed ..).measurableSet
theorem box_le_one {k : ℕ} {β : ℝ} (hb : 0≤β) (L : ℝ) (x : Coordinates k) : boxDensity β L x≤1 := by
  by_cases hx : x∈box k L
  · rw [boxDensity,indicator_of_mem hx]
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x.1] : 1≤1+|x.1|) (neg_nonpos.mpr hb)
  · simp [boxDensity,indicator_of_notMem hx]
theorem box_mass (k : ℕ) (β : ℝ) {L : ℝ} (h : 1≤L) :
    Integrable (@boxDensity k β L) ∧ 0<∫ x,boxDensity β L (x : Coordinates k) := by
  have cont : Continuous (fun x : Coordinates k => (rawPotential x)^(-β)) :=
    (raw_cont k).rpow_const (fun x => Or.inl (raw_pos x).ne')
  have int : Integrable (@boxDensity k β L) := ((cont.continuousOn.integrableOn_compact (box_compact k h)).integrable_indicator (box_closed k L).measurableSet)
  refine ⟨int,(integral_pos_iff_support_of_nonneg (box_nonnegative β L) int).mpr ?_⟩
  rw [box_support]
  exact (measure_ball_pos volume (0 : Coordinates k) zero_lt_one).trans_le (measure_mono (ball_subset_closedBall.trans (box_inside h)))
theorem box_power (k : ℕ) {β : ℝ} (b : 0<β) (L : ℝ) :
    ConvexOn ℝ (box k L) (fun x => (boxDensity β L x)^(-(1/β))) := by
  apply ((raw_convex k).subset (subset_univ _) (box_convex k L)).congr
  intro x hx
  have val : boxDensity β L x=(rawPotential x)^(-β) := Set.indicator_of_mem hx _
  simp only [val,←Real.rpow_mul (raw_pos x).le,show (-β)*(-(1/β))=1 by field_simp,Real.rpow_one]
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
open scoped Topology
theorem ray_radius {k : ℕ} {L : ℝ} (h : 0<L) (v : Coordinates k) (hv : v≠0) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0<r → (r • v∈box k L ↔ r≤R) := by
  let a := |v.1|/L
  let b := ‖v.2‖
  have an : 0≤a := div_nonneg (abs_nonneg _) h.le
  have bn : 0≤b := norm_nonneg _
  have mp : 0<max a b := by
    by_contra! zero
    have za : a=0 := le_antisymm ((le_max_left ..).trans zero) an
    have zb : b=0 := le_antisymm ((le_max_right ..).trans zero) bn
    apply hv
    apply Prod.ext
    · have x : |v.1|=0 := (div_eq_zero_iff.mp za).resolve_right h.ne'
      exact abs_eq_zero.mp x
    · exact norm_eq_zero.mp zb
  refine ⟨1/max a b,one_div_pos.mpr mp,?_⟩
  intro r hr
  change |r*v.1|≤L ∧ ‖r • v.2‖≤1 ↔ _
  rw [abs_mul,abs_of_pos hr,norm_smul,Real.norm_eq_abs,abs_of_pos hr,le_div_iff₀ mp,mul_max_of_nonneg _ _ hr.le, max_le_iff]
  have aa : r*a≤1 ↔ r*|v.1|≤L := by
    dsimp [a];rw [←mul_div_assoc,div_le_one h]
  exact and_congr_left fun _ => aa.symm

def finitePositiveRays {k : ℕ} (f : Coordinates k→ℝ) : Prop :=
  ∀ q>0,∀ v≠0,IntegrableOn (rayIntegrand q f v) (Ioi 0) ∧ 0<∫ r in Ioi 0,rayIntegrand q f v r

theorem box_all_rays (k : ℕ) (β : ℝ) {L : ℝ} (h : 0<L) : finitePositiveRays (@boxDensity k β L) := by
  intro q qp v hv
  obtain ⟨R,rp,cut⟩ := ray_radius h v hv
  let g (r : ℝ) := r^(q-1)*(1+|r*v.1|)^(-β)
  have cont : Continuous (fun r : ℝ => (1+|r*v.1|)^(-β)) :=
    (continuous_const.add (continuous_id.mul_const _).abs).rpow_const fun r => Or.inl (by dsimp;positivity)
  have ig : IntervalIntegrable g volume 0 R := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<q-1)).mul_continuousOn cont.continuousOn
  have indicator : Integrable ((Ioc 0 R).indicator g) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le).mp ig).integrable_indicator measurableSet_Ioc
  have eq (r : ℝ) (hr : 0<r) : rayIntegrand q (boxDensity β L) v r=(Ioc 0 R).indicator g r := by
    by_cases rb : r≤R
    · rw [Set.indicator_of_mem (show r∈Ioc 0 R from ⟨hr,rb⟩)]
      simp only [rayIntegrand,boxDensity,Set.indicator_of_mem ((cut r hr).mpr rb)]
      rfl
    · rw [Set.indicator_of_notMem (fun h : r∈Ioc 0 R => rb h.2)]
      simp [rayIntegrand,boxDensity,Set.indicator_of_notMem (fun h => rb ((cut r hr).mp h))]
  have int : IntegrableOn (rayIntegrand q (boxDensity β L) v) (Ioi 0) :=
    indicator.integrableOn.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr;exact (eq r hr).symm)
  refine ⟨int,(setIntegral_pos_iff_support_of_nonneg_ae ?_ int).mpr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (box_nonnegative ..)
  · apply (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr rp)).trans_le
    apply measure_mono
    exact fun r hr => ⟨(mul_pos (Real.rpow_pos_of_pos hr.1 _) (box_positive ((cut r hr.1).mpr hr.2.le))).ne',hr.1⟩
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
open scoped Topology ENNReal
def normalized {k : ℕ} (f : Coordinates k→ℝ) (x : Coordinates k) := (∫ y,f y)⁻¹*f x
def lawOf {k : ℕ} (f : Coordinates k→ℝ) : Measure (Coordinates k) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem normalized_probability {k : ℕ} {f : Coordinates k→ℝ} (intg : Integrable f)
    (positive : 0<∫ y,f y) (nn : ∀ x,0≤f x) : IsProbabilityMeasure (lawOf (normalized f)) := by
  constructor
  unfold normalized
  rw [lawOf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
    (intg.const_mul (∫ y,f y)⁻¹) (.of_forall (fun x => mul_nonneg (inv_nonneg.mpr positive.le) (nn x)))]
  simp [integral_const_mul,positive.ne']
theorem normalized_rays {k : ℕ} {f : Coordinates k→ℝ} (h : finitePositiveRays f) (positive : 0<∫ y,f y) :
    finitePositiveRays (normalized f) := by
  intro q qp v hv
  have eq (r : ℝ) : rayIntegrand q (normalized f) v r=(∫ y,f y)⁻¹*rayIntegrand q f v r := by unfold normalized rayIntegrand;ring
  have funEq : rayIntegrand q (normalized f) v=fun r => (∫y,f y)⁻¹*rayIntegrand q f v r := funext eq
  rw [funEq,integral_const_mul]
  exact ⟨(h q qp v hv).1.const_mul _,mul_pos (inv_pos.mpr positive) (h q qp v hv).2⟩
theorem normalized_power {k : ℕ} {β : ℝ} {f : Coordinates k→ℝ} {A : Set (Coordinates k)}
    (positive : 0<∫ y,f y) (nn : ∀ x,0≤f x) (c : ConvexOn ℝ A (fun x => (f x)^(-(1/β)))) :
    ConvexOn ℝ A (fun x => (normalized f x)^(-(1/β))) := by
  apply (ConvexOn.smul (Real.rpow_nonneg (inv_nonneg.mpr positive.le) (-(1/β))) c).congr
  intro x hx
  simp [normalized,Real.mul_rpow (inv_nonneg.mpr positive.le) (nn x)]
theorem normalized_gauge {k : ℕ} {f : Coordinates k→ℝ} {p : ℝ} (positive : 0<∫ y,f y) (pp : 0<p)
    (nn : ∀ x,0≤f x) (v : Coordinates k) :
    gauge p (normalized f) v=((∫ y,f y)⁻¹)^(-(1/p))*gauge p f v := by
  have eq (r : ℝ) : rayIntegrand p (normalized f) v r=(∫ y,f y)⁻¹*rayIntegrand p f v r := by unfold normalized rayIntegrand;ring
  have pos : 0≤p*∫ r in Ioi 0,rayIntegrand p f v r := mul_nonneg pp.le (setIntegral_nonneg measurableSet_Ioi (fun r hr => mul_nonneg (Real.rpow_nonneg hr.le _) (nn _)))
  simp only [gauge,eq,integral_const_mul,mul_left_comm p (∫ y,f y)⁻¹,Real.mul_rpow (inv_nonneg.mpr positive.le) pos]
theorem normalized_violation {k : ℕ} {f : Coordinates k→ℝ} {p : ℝ} (positive : 0<∫ y,f y) (pp : 0<p)
    (nn : ∀ x,0≤f x) {u v : Coordinates k} (h : gauge p f u+gauge p f v<gauge p f (u+v)) :
    gauge p (normalized f) u+gauge p (normalized f) v<gauge p (normalized f) (u+v) := by
  simp only [normalized_gauge positive pp nn,←mul_add]
  exact mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos (inv_pos.mpr positive) _)
theorem normalized_support {k : ℕ} {f : Coordinates k→ℝ} (h : 0<∫ y,f y) :
    Function.support (normalized f)=Function.support f := by
  ext x;simp [normalized,Function.mem_support,h.ne']
theorem law_even {k : ℕ} (f : Coordinates k→ℝ) (hf : Measurable f) (even : ∀ x,f (-x)=f x) :
    (lawOf f).map Neg.neg=lawOf f := by
  letI : (volume : Measure (Coordinates k)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  ext s hs
  rw [Measure.map_apply measurable_neg hs,lawOf,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  have h := (Measure.measurePreserving_neg (volume : Measure (Coordinates k))).restrict_preimage hs
  have hi := h.lintegral_comp_emb (Homeomorph.neg (Coordinates k)).measurableEmbedding (fun x => ENNReal.ofReal (f x))
  simpa [Function.comp_def,even] using hi
end SharpBallBody
end

section
namespace SharpBallBody
open Set MeasureTheory Real Filter Metric
open scoped Topology

theorem plane_local_box (k : ℕ) {B u v : ℝ} (hb : (k+2:ℝ)≤B) (hu : 0<u) (hv : 0<v) (uv : u+v=1)
    (K : Set (Coordinates k)) (ck : IsCompact K) : ∃ Q : Set (Coordinates k),IsCompact Q ∧ K⊆Q ∧
      boxIntegralBound Q B (B-(k+2)) u v := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0
  have ce : Continuous e := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply ((0:Fin (k+2)).succAbove j))
  have back (z : Coordinates k) : e.symm z=Fin.cons z.1 z.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  have cb : Continuous e.symm := by
    rw [show (e.symm : Coordinates k→Grid (k+2))=(fun z => Fin.cons z.1 z.2) from funext back]
    exact (continuous_cons _).comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨R,rp,reach⟩ := (ck.image cb).isBounded.exists_pos_norm_le
  let S := gridBox (k+2) R
  refine ⟨e '' S,(grid_compact _ _).image ce,?_,?_⟩
  · intro z hz
    refine ⟨e.symm z,grid_mem.mpr (fun i => ?_),e.apply_symm_apply z⟩
    have normB := (norm_le_pi_norm (e.symm z) i).trans (reach _ ⟨z,hz,rfl⟩)
    exact abs_le.mp normB
  · intro f g h cf cg ch fp gp hp cross
    have val (q : Coordinates k→ℝ) : (∫z in e '' S,q z)=∫x in S,q (e x) :=
      mp.setIntegral_image_emb e.measurableEmbedding q S
    rw [val,val,val]
    rw [show B-((k:ℝ)+2)=B-((k+2:ℕ):ℝ) by push_cast;ring]
    apply borell_grid (k+2) (B:=B) (by exact_mod_cast hb) hu hv uv rp _ _ _ (cf.comp ce) (cg.comp ce) (ch.comp ce) (fun _ => fp _) (fun _ => gp _) (fun _ => hp _)
    intro x hx y hy
    exact cross (e x) ⟨x,hx,rfl⟩ (e y) ⟨y,hy,rfl⟩

theorem power_mean_cross {k : ℕ} {B : ℝ} (bp : 0<B) {w : Coordinates k→ℝ} (wp : ∀ z,0<w z)
    (hw : ConvexOn ℝ univ (fun x => (w x)^(-(1/B)))) {u v : ℝ} (hu : 0<u) (hv : 0<v) (uv : u+v=1)
    (x y : Coordinates k) : negativeMean B u v (w x) (w y) ≤ w (u • x+v • y) := by
  rw [negativeMean,if_neg bp.ne']
  have c := hw.2 (mem_univ x) (mem_univ y) hu.le hv.le uv
  have b := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (wp _) (-(1/B))) c (neg_nonpos.mpr bp.le)
  simpa only [smul_eq_mul,←Real.rpow_mul (wp _).le,show (-(1/B))*(-B)=1 by field_simp,Real.rpow_one] using b

theorem law_integral_on {k : ℕ} {w : Coordinates k→ℝ} {K : Set (Coordinates k)} (hk : MeasurableSet K)
    (hi : IntegrableOn w K) (nn : ∀ z,0≤w z) : (lawOf w).real K=∫x in K,w x := by
  rw [lawOf,withDensity_real_apply _ hk,←ofReal_integral_eq_lintegral_ofReal hi (.of_forall nn),ENNReal.toReal_ofReal (integral_nonneg nn)]

/-- Borell's density-to-measure implication for these explicit densities, proved by
one-dimensional quantile transport, tensorization and approximation of compact sets. -/
theorem convex_power_law {k : ℕ} {B : ℝ} (hb : (k+2:ℝ)≤B) {w : Coordinates k→ℝ}
    (cw : Continuous w) (wp : ∀ z,0<w z) (hw : ConvexOn ℝ univ (fun x => (w x)^(-(1/B))))
    {S : Set (Coordinates k)} (cs : IsClosed S) (vs : Convex ℝ S) :
    setwiseConcave (B-(k+2)) (lawOf (S.indicator w)) := by
  intro A D C ca cd cc ma md u v hu hv uv mix
  have bp : 0<B := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have val {K : Set (Coordinates k)} (comp : IsCompact K) :
      (lawOf (S.indicator w)).real K=∫x in K∩S,w x := by
    have qi := cw.continuousOn.integrableOn_compact (μ:=volume) (comp.inter_right cs)
    have qi' : IntegrableOn (S.indicator w) K := by rw [integrableOn_indicator_iff cs.measurableSet.nullMeasurableSet];simpa only [inter_comm S K] using qi
    rw [law_integral_on comp.measurableSet qi' (fun z => Set.indicator_nonneg (fun a _ => (wp a).le) z),setIntegral_indicator cs.measurableSet]
  rw [val ca] at ma
  rw [val cd] at md
  rw [val ca,val cd,val cc]
  obtain ⟨Q,cq,inside,bbl⟩ := plane_local_box k hb hu hv uv ((A∪D)∪C) ((ca.union cd).union cc)
  apply compact_weighted_mean cq (ca.inter_right cs) (cd.inter_right cs) (cc.inter_right cs)
    (fun _ h => inside (Or.inl (Or.inl h.1))) (fun _ h => inside (Or.inl (Or.inr h.1)))
    (fun _ h => inside (Or.inr h.1)) bp (sub_nonneg.mpr hb) hu hv uv bbl w cw wp
    (power_mean_cross bp wp hw hu hv uv) ma md
  exact fun x hx y hy => ⟨mix x hx.1 y hy.1,vs hx.2 hy.2 hu.le hv.le uv⟩
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
open scoped Topology

def penalty (r : ℝ) := exp (max r 0)-1
def barriers {k : ℕ} (L : ℝ) (x : Coordinates k) := penalty (|x.1|-L)+penalty (‖x.2‖-1)
def softPotential {k : ℕ} (L : ℝ) (m : ℕ) (x : Coordinates k) := rawPotential x+(m+1:ℝ)*barriers L x
def softDensity {k : ℕ} (β L : ℝ) (m : ℕ) (x : Coordinates k) := (softPotential L m x)^(-β)
theorem penalty_nonneg (r : ℝ) : 0≤penalty r := sub_nonneg.mpr (Real.one_le_exp (le_max_right ..))
theorem penalty_zero {r : ℝ} : penalty r=0 ↔ r≤0 := by simp [penalty,sub_eq_zero,Real.exp_eq_one_iff]
theorem barriers_nonneg {k : ℕ} (L : ℝ) (x : Coordinates k) : 0≤barriers L x := add_nonneg (penalty_nonneg _) (penalty_nonneg _)
theorem barriers_zero {k : ℕ} (L : ℝ) (x : Coordinates k) : barriers L x=0 ↔ x∈box k L := by
  simp [barriers,add_eq_zero_iff_of_nonneg (penalty_nonneg _) (penalty_nonneg _),penalty_zero,box]
theorem soft_pos {k : ℕ} (L : ℝ) (m : ℕ) (x : Coordinates k) : 0<softPotential L m x :=
  add_pos_of_pos_of_nonneg (raw_pos _) (mul_nonneg (by positivity) (barriers_nonneg _ _))
theorem soft_cont {k : ℕ} (L : ℝ) (m : ℕ) : Continuous (@softPotential k L m) := by
  unfold softPotential rawPotential barriers penalty;fun_prop
theorem soft_density_cont {k : ℕ} (β L : ℝ) (m : ℕ) : Continuous (@softDensity k β L m) :=
  (soft_cont L m).rpow_const (fun x => Or.inl (soft_pos L m x).ne')
theorem soft_density_pos {k : ℕ} (β L : ℝ) (m : ℕ) (x : Coordinates k) : 0<softDensity β L m x :=
  Real.rpow_pos_of_pos (soft_pos _ _ _) _
theorem soft_even {k : ℕ} (β L : ℝ) (m : ℕ) (x : Coordinates k) : softDensity β L m (-x)=softDensity β L m x := by
  simp [softDensity,softPotential,barriers,rawPotential]

theorem penalty_comp_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E→ℝ}
    (h : ConvexOn ℝ univ f) (a : ℝ) : ConvexOn ℝ univ (fun x => penalty (f x-a)) := by
  have h0 : ConvexOn ℝ univ (fun x => max (f x-a) 0) := (h.add_const (-a)).sup (convexOn_const 0 convex_univ)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv sum
  have hi := exp_le_exp.mpr (h0.2 (mem_univ x) (mem_univ y) hu hv sum)
  have ho := convexOn_exp.2 (mem_univ (max (f x-a) 0)) (mem_univ (max (f y-a) 0)) hu hv sum
  change exp (max (f (u • x+v • y)-a) 0)-1≤u*(exp (max (f x-a) 0)-1)+v*(exp (max (f y-a) 0)-1)
  simp only [smul_eq_mul] at hi ho
  linarith
theorem soft_convex (k : ℕ) (L : ℝ) (m : ℕ) : ConvexOn ℝ univ (@softPotential k L m) := by
  have fst : ConvexOn ℝ univ (fun x : Coordinates k => |x.1|) := by
    simpa [Function.comp_def] using (convexOn_norm (E:=ℝ) convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ (Fin (k+1)→ℝ))
  exact (raw_convex k).add (ConvexOn.smul (show (0:ℝ)≤m+1 by positivity)
    ((penalty_comp_convex fst L).add (penalty_comp_convex (transverse_convex k) 1)))
theorem soft_power (k : ℕ) {β : ℝ} (βp : 0<β) (L : ℝ) (m : ℕ) :
    ConvexOn ℝ univ (fun x : Coordinates k => (softDensity β L m x)^(-(1/β))) := by
  apply (soft_convex k L m).congr;intro x hx
  simp only [softDensity,←Real.rpow_mul (soft_pos L m x).le,show (-β)*(-(1/β))=1 by field_simp,Real.rpow_one]
theorem soft_growth {k : ℕ} {L : ℝ} (hL : 1≤L) (m : ℕ) (x : Coordinates k) :
    exp (‖x‖-L)≤softPotential L m x := by
  have raw : 1≤rawPotential x := le_add_of_nonneg_right (abs_nonneg _)
  have B := barriers_nonneg L x
  have low : 1+barriers L x≤softPotential L m x := by unfold softPotential;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) B]
  apply le_trans _ low
  change exp (max |x.1| ‖x.2‖-L)≤_
  rcases le_total |x.1| ‖x.2‖ with a|a
  · rw [max_eq_right a]
    have hi := exp_le_exp.mpr (le_trans (sub_le_sub_left hL _) (le_max_left (‖x.2‖-1) 0))
    unfold barriers penalty
    linarith [penalty_nonneg (|x.1|-L),show 0≤exp (max (|x.1|-L) 0)-1 from penalty_nonneg _]
  · rw [max_eq_left a]
    have hi := exp_le_exp.mpr (le_max_left (|x.1|-L) 0)
    unfold barriers penalty
    linarith [show 0≤exp (max (‖x.2‖-1) 0)-1 from penalty_nonneg _]

theorem soft_domination {k : ℕ} {β L : ℝ} (βp : 0<β) (hL : 1≤L) (m : ℕ) (x : Coordinates k) :
    softDensity β L m x≤exp (β*L)*exp (-β*‖x‖) := by
  have q := Real.rpow_le_rpow_of_nonpos (exp_pos _) (soft_growth hL m x) (neg_nonpos.mpr βp.le)
  refine q.trans_eq ?_;rw [←Real.exp_mul,←Real.exp_add];congr 1;ring
theorem soft_mass (k : ℕ) {β L : ℝ} (βp : 0<β) (hL : 1≤L) (m : ℕ) :
    Integrable (@softDensity k β L m) ∧ 0<∫ x : Coordinates k,softDensity β L m x := by
  letI : (volume : Measure (Coordinates k)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have expInt : Integrable (fun x : Coordinates k => exp (-β*‖x‖)) := by
    apply (integrable_fun_norm_addHaar volume (f := fun r => exp (-β*r))).2
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=((Module.finrank ℝ (Coordinates k)-1 : ℕ):ℝ)) (p:=1) (b:=β)
      (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) zero_lt_one βp
    simpa only [rpow_natCast,rpow_one,smul_eq_mul] using H
  have intg := (expInt.const_mul (exp (β*L))).mono' (soft_density_cont β L m).aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (soft_density_pos β L m x).le];exact soft_domination βp hL m x))
  refine ⟨intg,(integral_pos_iff_support_of_nonneg (fun x => (soft_density_pos _ _ _ x).le) intg).mpr ?_⟩
  rw [show Function.support (@softDensity k β L m)=univ from Set.eq_univ_of_forall (fun x => (soft_density_pos ..).ne')]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Filter
open scoped Topology

theorem soft_ray_dom {k : ℕ} {β L : ℝ} (bp : 0<β) (hL : 1≤L) (m : ℕ)
    (q : ℝ) (v : Coordinates k) {r : ℝ} (rp : 0<r) :
    ‖rayIntegrand q (softDensity β L m) v r‖≤ exp (β*L)*(r^(q-1)*exp (-(β*‖v‖)*r)) := by
  unfold rayIntegrand
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg rp.le _) (soft_density_pos _ _ _ _).le)]
  have h := mul_le_mul_of_nonneg_left (soft_domination bp hL m (r • v)) (rpow_nonneg rp.le (q-1))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp] at h
  exact h.trans_eq (by rw [show -β*(r*‖v‖)=-(β*‖v‖)*r by ring];ring)
theorem envelope_int {k : ℕ} {β L q : ℝ} (bp : 0<β) (qp : 0<q) {v : Coordinates k} (hv : v≠0) :
    IntegrableOn (fun r : ℝ => exp (β*L)*(r^(q-1)*exp (-(β*‖v‖)*r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=q-1) (by linarith) zero_lt_one (mul_pos bp (norm_pos_iff.mpr hv))
  unfold IntegrableOn
  simpa only [Real.rpow_one] using h.const_mul (exp (β*L))

theorem soft_all_rays (k : ℕ) {β L : ℝ} (bp : 0<β) (hL : 1≤L) (m : ℕ) : finitePositiveRays (@softDensity k β L m) := by
  intro q qp v hv
  have intg : IntegrableOn (rayIntegrand q (softDensity β L m) v) (Ioi 0) :=
    (envelope_int (L:=L) bp qp hv).mono' (by apply Measurable.aestronglyMeasurable;exact ((measurable_id.pow_const _).mul ((soft_density_cont β L m).measurable.comp (by fun_prop))))
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr;exact soft_ray_dom bp hL m q v hr)
  have pos (r : ℝ) (hr : 0<r) : 0<rayIntegrand q (softDensity β L m) v r :=
    mul_pos (rpow_pos_of_pos hr _) (soft_density_pos _ _ _ _)
  refine ⟨intg,(setIntegral_pos_iff_support_of_nonneg_ae ?_ intg).mpr ?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact (pos _ hr).le
  · exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a:=(0:ℝ)))).trans_le (measure_mono (fun r hr => ⟨(pos _ hr).ne',hr⟩))

theorem soft_density_limit {k : ℕ} {β : ℝ} (bp : 0<β) (L : ℝ) (x : Coordinates k) :
    Tendsto (fun m : ℕ => softDensity β L m x) atTop (𝓝 (boxDensity β L x)) := by
  by_cases hx : x∈box k L
  · simpa only [softDensity,softPotential,(barriers_zero L x).mpr hx,mul_zero,add_zero,
      boxDensity,indicator_of_mem hx,rawPotential] using (tendsto_const_nhds (f:=atTop) (x:=(rawPotential x)^(-β)))
  · have pos := lt_of_le_of_ne (barriers_nonneg L x) (Ne.symm (mt (barriers_zero L x).mp hx))
    have lim : Tendsto (fun m : ℕ => softPotential L m x) atTop atTop := by
      exact tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_mul_const pos)
    rw [boxDensity,indicator_of_notMem hx]
    exact (tendsto_rpow_neg_atTop bp).comp lim

theorem soft_gauge_limit {k : ℕ} {β L p : ℝ} (bp : 0<β) (hL : 1≤L) (pp : 0<p) {v : Coordinates k} (hv : v≠0) :
    Tendsto (fun m : ℕ => gauge p (softDensity β L m) v) atTop (𝓝 (gauge p (boxDensity β L) v)) := by
  have lim : Tendsto (fun m : ℕ => ∫ r in Ioi 0,rayIntegrand p (softDensity β L m) v r) atTop
      (𝓝 (∫ r in Ioi 0,rayIntegrand p (boxDensity β L) v r)) := by
    apply tendsto_integral_of_dominated_convergence (fun r : ℝ => exp (β*L)*(r^(p-1)*exp (-(β*‖v‖)*r)))
    · exact fun m => (soft_all_rays k bp hL m p pp v hv).1.aestronglyMeasurable
    · exact envelope_int bp pp hv
    · intro m;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
      exact soft_ray_dom bp hL m p v hr
    · exact ae_of_all _ fun r => (soft_density_limit bp L (r • v)).const_mul _
  have pos := (box_all_rays k β (zero_lt_one.trans_le hL) p pp v hv).2
  exact (lim.const_mul p).rpow_const (Or.inl (mul_pos pp pos).ne')

theorem soft_violation (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ R : ℝ,1≤R ∧ ∃ m : ℕ,
      gauge p (softDensity β (2*R) m) (axis k)+gauge p (softDensity β (2*R) m) (lateral k R)<
      gauge p (softDensity β (2*R) m) (axis k+lateral k R) := by
  obtain ⟨R,r,witness⟩ := compact_violation k b hp
  have bp : 0<β := by linarith
  have pp : 0<p := by linarith
  have pos : 0<R := by linarith
  have lim := @soft_gauge_limit k β (2*R) p bp (by linarith) pp
  have aa : axis k≠0 := by intro h;have := congrArg Prod.fst h;norm_num [axis] at this
  have zz : lateral k R≠0 := by intro h;have := congrArg (fun v : Coordinates k => v.2 0) h;simp [lateral,pos.ne'] at this
  have az : axis k+lateral k R≠0 := by intro h;have := congrArg Prod.fst h;norm_num [axis,lateral] at this
  exact ⟨R,r,((lim aa).add (lim zz) |>.eventually_lt (lim az) witness).exists⟩
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
/-- Pointwise Borell density criterion on the full-dimensional positive set, together
with the associated Lebesgue probability law and the actual Ball ray integrals. -/
def densityWitness {k : ℕ} (β p : ℝ) (f : Coordinates k→ℝ) : Prop :=
  Measurable f ∧ (∀ x,0≤f x) ∧ IsProbabilityMeasure (lawOf f) ∧ (lawOf f).map Neg.neg=lawOf f ∧
  (∀ x,f (-x)=f x) ∧ closedBall 0 1⊆Function.support f ∧
  ConvexOn ℝ (Function.support f) (fun x => (f x)^(-(1/β))) ∧ finitePositiveRays f ∧
  ∃ x y,gauge p f x+gauge p f y<gauge p f (x+y)

theorem compact_density_witness (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ L : ℝ,1≤L ∧ densityWitness β p (normalized (@boxDensity k β L)) := by
  obtain ⟨R,r,bad⟩ := compact_violation k b hp
  let L := 2*R
  have l : 1≤L := by dsimp [L];linarith
  let f := @boxDensity k β L
  have mass := box_mass k β l
  have nn := box_nonnegative (k:=k) β L
  have meas : Measurable (normalized f) := measurable_const.mul (box_measure k β L)
  have ev (x) : normalized f (-x)=normalized f x := by simp [f,normalized,box_even]
  have sup : Function.support (normalized f)=box k L := (normalized_support mass.2).trans (box_support ..)
  refine ⟨L,l,meas,(fun x => mul_nonneg (inv_nonneg.mpr mass.2.le) (nn x)),normalized_probability mass.1 mass.2 nn,
    law_even _ meas ev,ev,sup ▸ box_inside l,sup ▸ normalized_power mass.2 nn (box_power k (by linarith : 0<β) L),
    normalized_rays (box_all_rays k β (zero_lt_one.trans_le l)) mass.2,axis k,lateral k R,?_⟩
  exact normalized_violation mass.2 (by linarith) nn bad

theorem positive_density_witness (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ (L : ℝ) (m : ℕ),1≤L ∧ densityWitness β p (normalized (@softDensity k β L m)) ∧
      Continuous (normalized (@softDensity k β L m)) ∧ ∀ x,0<normalized (@softDensity k β L m) x := by
  obtain ⟨R,r,m,bad⟩ := soft_violation k b hp
  let L := 2*R
  have l : 1≤L := by dsimp [L];linarith
  have bp : 0<β := by linarith
  let f := @softDensity k β L m
  have mass := soft_mass k bp l m
  have nn (x : Coordinates k) := (soft_density_pos β L m x).le
  have cont : Continuous (normalized f) := continuous_const.mul (soft_density_cont β L m)
  have ev (x) : normalized f (-x)=normalized f x := by simp [f,normalized,soft_even]
  have pos (x) : 0<normalized f x := mul_pos (inv_pos.mpr mass.2) (soft_density_pos ..)
  have sup : Function.support (normalized f)=univ := Set.eq_univ_of_forall (fun x => (pos x).ne')
  refine ⟨L,m,l,⟨cont.measurable,(fun x => (pos x).le),normalized_probability mass.1 mass.2 nn,
    law_even _ cont.measurable ev,ev,sup ▸ subset_univ _,sup ▸ normalized_power mass.2 nn (soft_power k bp L m),
    normalized_rays (soft_all_rays k bp l m) mass.2,axis k,lateral k R,?_⟩,cont,pos⟩
  exact normalized_violation mass.2 (by linarith) nn bad
end SharpBallBody
end

section
namespace SharpBallBody
open Set Real MeasureTheory

theorem gauge_nonnegative {k : ℕ} {p : ℝ} (hp : 0≤p) {f : Coordinates k→ℝ} (nn : ∀ z,0≤f z) (x) : 0≤gauge p f x := by
  apply rpow_nonneg
  apply mul_nonneg hp
  exact setIntegral_nonneg measurableSet_Ioi (fun r hr => mul_nonneg (rpow_nonneg hr.le _) (nn _))

theorem gauge_smul_pos {k : ℕ} {p c : ℝ} (hp : 0<p) (cp : 0<c) {f : Coordinates k→ℝ}
    (nn : ∀ z,0≤f z) (v : Coordinates k) : gauge p f (c • v)=c*gauge p f v := by
  have pt (r : ℝ) (h : r∈Ioi 0) : rayIntegrand p f (c • v) r=c^(-(p-1))*rayIntegrand p f v (c*r) := by
    unfold rayIntegrand
    rw [Real.mul_rpow cp.le h.le,smul_smul,mul_comm r c]
    rw [←mul_assoc,←mul_assoc,←rpow_add cp,neg_add_cancel,rpow_zero,one_mul]
  have total : (∫ r in Ioi 0,rayIntegrand p f (c • v) r)=c^(-p)*(∫ r in Ioi 0,rayIntegrand p f v r) := by
    rw [setIntegral_congr_fun measurableSet_Ioi pt,integral_const_mul,integral_comp_mul_left_Ioi _ 0 cp,mul_zero,smul_eq_mul,←mul_assoc,←rpow_neg_one,←rpow_add cp]
    congr 2
    ring
  have nonneg : 0≤p*∫ r in Ioi 0,rayIntegrand p f v r := mul_nonneg hp.le
    (setIntegral_nonneg measurableSet_Ioi (fun _ hr => mul_nonneg (rpow_nonneg hr.le _) (nn _)))
  unfold gauge
  rw [total,mul_left_comm p,mul_rpow (rpow_nonneg cp.le _) nonneg,←rpow_mul cp.le,show (-p)*(-(1/p))=1 by field_simp,rpow_one]

theorem ball_body_nonconvex {k : ℕ} {β p : ℝ} {f : Coordinates k→ℝ} (hp : 0<p)
    (h : densityWitness β p f) : ¬Convex ℝ {z | gauge p f z≤1} := by
  obtain ⟨_,nn,_,_,_,_,_,rays,x,y,bad⟩ := h
  have gx : x≠0 := by rintro rfl;simp only [zero_add] at bad;linarith [gauge_nonnegative hp.le nn 0]
  have gy : y≠0 := by rintro rfl;simp only [add_zero] at bad;linarith [gauge_nonnegative hp.le nn 0]
  let a := gauge p f x
  let b := gauge p f y
  have ap : 0<a := rpow_pos_of_pos (mul_pos hp (rays p hp x gx).2) _
  have bp : 0<b := rpow_pos_of_pos (mul_pos hp (rays p hp y gy).2) _
  have sp := add_pos ap bp
  intro convex
  have xm : a⁻¹ • x ∈ {z | gauge p f z≤1} := by
    change gauge p f (a⁻¹ • x)≤1
    rw [gauge_smul_pos hp (inv_pos.mpr ap) nn]
    exact (inv_mul_cancel₀ ap.ne').le
  have ym : b⁻¹ • y ∈ {z | gauge p f z≤1} := by
    change gauge p f (b⁻¹ • y)≤1
    rw [gauge_smul_pos hp (inv_pos.mpr bp) nn]
    exact (inv_mul_cancel₀ bp.ne').le
  have c := convex xm ym (div_nonneg ap.le sp.le) (div_nonneg bp.le sp.le)
    (show a/(a+b)+b/(a+b)=1 by field_simp)
  have expr : (a/(a+b)) • a⁻¹ • x+(b/(a+b)) • b⁻¹ • y=(a+b)⁻¹ • (x+y) := by
    rw [smul_add,smul_smul,smul_smul]
    congr 2 <;> field_simp
  rw [expr] at c
  change gauge p f ((a+b)⁻¹ • (x+y))≤1 at c
  rw [gauge_smul_pos hp (inv_pos.mpr sp) nn,←div_eq_inv_mul,div_le_one sp] at c
  exact bad.not_ge c
end SharpBallBody
end

section
namespace SharpBallBody
open Real MeasureTheory Set Metric

/-- A probability counterexample coupled to the actual setwise κ-concavity inequality.
The parameter b=−1/κ is zero in the limiting convex-measure class. -/
def ballBodyWitness {k : ℕ} (b β p : ℝ) (f : Coordinates k→ℝ) : Prop :=
  densityWitness β p f ∧ borelConcave b (lawOf f) ∧ ¬Convex ℝ {z | gauge p f z≤1}

/-- The bounded rectangular construction in dimension k+2. At β=k+2 its
probability law satisfies the minimum form of the convex-measure inequality. -/
theorem compact_ball_body_counterexample (k : ℕ) {β p : ℝ} (hb : (k+2:ℝ)≤β) (hp : β-1<p) :
    ∃ L : ℝ,1≤L ∧ ballBodyWitness (β-(k+2)) β p (normalized (@boxDensity k β L)) ∧
      IsCompact (Function.support (normalized (@boxDensity k β L))) := by
  have b : 2≤β := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have bp : 0<β := by linarith
  obtain ⟨L,l,density⟩ := compact_density_witness k b hp
  let f := @boxDensity k β L
  have mass := box_mass k β l
  let c := (∫ y,f y)⁻¹
  have cp : 0<c := inv_pos.mpr mass.2
  let w (x : Coordinates k) := c*(rawPotential x)^(-β)
  have wp (x) : 0<w x := mul_pos cp (rpow_pos_of_pos (raw_pos x) _)
  have cw : Continuous w := continuous_const.mul ((raw_cont k).rpow_const (fun x => Or.inl (raw_pos x).ne'))
  have hw : ConvexOn ℝ univ (fun x => (w x)^(-(1/β))) := by
    apply (ConvexOn.smul (rpow_nonneg cp.le (-(1/β))) (raw_convex k)).congr
    intro x _
    simp only [w,Pi.smul_apply,smul_eq_mul,mul_rpow cp.le (rpow_nonneg (raw_pos x).le _),
      ←rpow_mul (raw_pos x).le,show (-β)*(-(1/β))=1 by field_simp,rpow_one]
  have eq : normalized f=(box k L).indicator w := by
    funext x
    by_cases hx : x∈box k L <;> simp [w,c,f,normalized,boxDensity,rawPotential,hx]
  have setwise := convex_power_law hb cw wp hw (box_closed k L) (box_convex k L)
  rw [←eq] at setwise
  have prob : IsProbabilityMeasure (lawOf (normalized f)) := density.2.2.1
  letI := prob
  have sup := (normalized_support mass.2).trans (box_support k β L)
  exact ⟨L,l,⟨density,borel_of_compact (sub_nonneg.mpr hb) setwise,ball_body_nonconvex (by linarith) density⟩,sup ▸ box_compact k l⟩

/-- The continuous exponential-barrier construction in dimension k+2.
Its probability density is everywhere positive and all positive ray moments are finite. -/
theorem positive_ball_body_counterexample (k : ℕ) {β p : ℝ} (hb : (k+2:ℝ)≤β) (hp : β-1<p) :
    ∃ (L : ℝ) (m : ℕ),1≤L ∧ ballBodyWitness (β-(k+2)) β p (normalized (@softDensity k β L m)) ∧
      Continuous (normalized (@softDensity k β L m)) ∧ ∀ x,0<normalized (@softDensity k β L m) x := by
  have b : 2≤β := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have bp : 0<β := by linarith
  obtain ⟨L,m,l,density,cw,wp⟩ := positive_density_witness k b hp
  let f := @softDensity k β L m
  have hw := normalized_power (soft_mass k bp l m).2 (fun x : Coordinates k => (soft_density_pos β L m x).le) (soft_power k bp L m)
  have setwise := convex_power_law hb cw wp hw isClosed_univ convex_univ
  simp only [indicator_univ] at setwise
  have prob : IsProbabilityMeasure (lawOf (normalized f)) := density.2.2.1
  letI := prob
  exact ⟨L,m,l,⟨density,borel_of_compact (sub_nonneg.mpr hb) setwise,ball_body_nonconvex (by linarith) density⟩,cw,wp⟩

/-- Bobkov's volume exponent p=n fails in every dimension n≥2 for each κ<−1. -/
theorem volume_exponent_counterexample (k : ℕ) {κ : ℝ} (hk : κ < -1) :
    ∃ f : Coordinates k→ℝ,ballBodyWitness (-(1/κ)) ((k+2:ℝ)-1/κ) (k+2) f ∧
      Continuous f ∧ ∀ x,0<f x := by
  have hn : κ<0 := by linarith
  have small : -(1/κ)<1 := by
    have h := (div_lt_one (by linarith : 0 < -κ)).mpr (by linarith : 1 < -κ)
    simpa using h
  have hnon := (one_div_neg.mpr hn).le
  obtain ⟨L,m,_,w,c,p⟩ := positive_ball_body_counterexample k
    (β:=(k+2:ℝ)-1/κ) (p:=(k+2:ℝ)) (by linarith) (by linarith)
  exact ⟨_,by convert w using 1 <;> ring,c,p⟩

end SharpBallBody
end
