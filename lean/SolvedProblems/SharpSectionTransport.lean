module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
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
