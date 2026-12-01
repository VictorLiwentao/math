module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
noncomputable section

section
namespace DiameterDiskDepth
open Real Set MeasureTheory
def capArea (n : ℕ) (v : ℝ) := ∫ x in 0..v, sin x^n
def cutCos (c r t : ℝ) := (t^2+c^2-r^2)/(2*t*c)
def opening (c r t : ℝ) := arccos (cutCos c r t)
def pairedArea (n : ℕ) (c r t : ℝ) := capArea n (opening c r t)+capArea n (opening r c t)
theorem cap_deriv (n : ℕ) (x : ℝ) : HasDerivAt (capArea n) (sin x^n) x :=
  (continuous_sin.pow n).integral_hasStrictDerivAt 0 x |>.hasDerivAt
theorem cap_nonneg (n : ℕ) {x : ℝ} (hx : x∈Icc (0:ℝ) π) : 0≤capArea n x :=
  intervalIntegral.integral_nonneg hx.1 (fun y hy => pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans hx.2)) _)
theorem cap_mono (n : ℕ) : MonotoneOn (capArea n) (Icc 0 π) := by
  intro x hx y hy le
  have := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (a:=0) (b:=x) (c:=y)
    ((continuous_sin.pow n).intervalIntegrable ..) ((continuous_sin.pow n).intervalIntegrable ..)
  have nn := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun z => sin z^n) le
    (fun z hz => pow_nonneg (sin_nonneg_of_nonneg_of_le_pi (hx.1.trans hz.1) (hz.2.trans hy.2)) _)
  change _ + _ = _ at this
  unfold capArea; change (∫ z in 0..x, sin z^n) + (∫ z in x..y, sin z^n) = (∫ z in 0..y, sin z^n) at this; linarith
theorem cap_reflect (n : ℕ) (x : ℝ) : capArea n (π-x)+capArea n x=capArea n π := by
  have refl := intervalIntegral.integral_comp_sub_left (a:=0) (b:=x) (fun z => sin z^n) π
  simp only [sin_pi_sub,sub_zero] at refl
  unfold capArea; rw [refl]
  exact intervalIntegral.integral_add_adjacent_intervals ((continuous_sin.pow n).intervalIntegrable ..) ((continuous_sin.pow n).intervalIntegrable ..)
theorem inside_cut {c r t : ℝ} (hc : 0<c) (hr : 0<r) (ht : 0<t)
    (left : c-r<t) (right : r-c<t) (top : t<c+r) : cutCos c r t∈Ioo (-1:ℝ) 1 := by
  have den : 0<2*t*c := by positivity
  constructor
  · apply (lt_div_iff₀ den).mpr
    nlinarith [mul_pos (show 0<t+c-r by linarith) (show 0<t+c+r by linarith)]
  · apply (div_lt_iff₀ den).mpr
    nlinarith [mul_pos (show 0<c+r-t by linarith) (show 0<r-c+t by linarith)]

theorem cut_deriv {t c : ℝ} (ht : 0<t) (hc : 0<c) (r : ℝ) :
    HasDerivAt (cutCos c r) ((t^2-c^2+r^2)/(2*c*t^2)) t := by
  have num := (((hasDerivAt_id t).fun_pow 2).add_const (c^2)).sub_const (r^2)
  have den := ((hasDerivAt_id t).const_mul 2).mul_const c
  have H := num.div den (by dsimp; positivity)
  convert H using 1
  · rfl
  · dsimp; field_simp [ht.ne',hc.ne']; ring

def capSlope (n : ℕ) (c r t : ℝ) := -(sin (opening c r t)^n*(t^2-c^2+r^2))/(2*t^2*(c*sin (opening c r t)))
theorem portion_deriv (n : ℕ) {c r t : ℝ} (hc : 0<c) (ht : 0<t) (interior : cutCos c r t∈Ioo (-1:ℝ) 1) :
    HasDerivAt (fun x => capArea n (opening c r x)) (capSlope n c r t) t := by
  have ang := (hasDerivAt_arccos interior.1.ne' interior.2.ne).comp t (cut_deriv ht hc r)
  have H := (cap_deriv n (opening c r t)).comp t ang
  convert H using 1
  · rfl
  · unfold capSlope opening; rw [sin_arccos]; ring

theorem height_eq {c r t : ℝ} (hc : 0<c) (hr : 0<r) (ht : 0<t)
    (ac : cutCos c r t∈Ioo (-1:ℝ) 1) (ar : cutCos r c t∈Ioo (-1:ℝ) 1) :
    c*sin (opening c r t)=r*sin (opening r c t) := by
  have a : 0<sin (opening c r t) := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr ac.2) (arccos_lt_pi.mpr ac.1)
  have b : 0<sin (opening r c t) := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr ar.2) (arccos_lt_pi.mpr ar.1)
  have sq (c r : ℝ) (h : cutCos c r t∈Ioo (-1:ℝ) 1) : sin (opening c r t)^2=1-(cutCos c r t)^2 := by
    have id := sin_sq_add_cos_sq (opening c r t)
    rw [show cos (opening c r t)=cutCos c r t from cos_arccos h.1.le h.2.le] at id; linarith
  have same : (c*sin (opening c r t))^2=(r*sin (opening r c t))^2 := by
    rw [mul_pow,mul_pow,sq _ _ ac,sq _ _ ar]; unfold cutCos
    field_simp [hc.ne',hr.ne',ht.ne']; ring
  nlinarith [mul_pos hc a,mul_pos hr b]

theorem interior_decreases (n : ℕ) {c r t : ℝ} (hc : 0<c) (hr : 0<r) (ord : r≤c) (ht : 0<t)
    (lo : c-r<t) (hi : t<c+r) :
    ∃ D : ℝ, HasDerivAt (pairedArea n c r) D t ∧ D<0 := by
  have lr : r-c<t := by linarith
  have A := inside_cut hc hr ht lo lr hi
  have B := inside_cut hr hc ht lr lo (by linarith : t<r+c)
  refine ⟨_,(portion_deriv n hc ht A).add (portion_deriv n hr ht B),?_⟩
  let a := sin (opening c r t); let b := sin (opening r c t)
  have pa : 0<a := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr A.2) (arccos_lt_pi.mpr A.1)
  have pb : 0<b := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr B.2) (arccos_lt_pi.mpr B.1)
  have eq : c*a=r*b := height_eq hc hr ht A B
  have le : a≤b := by nlinarith [mul_le_mul_of_nonneg_right ord pa.le]
  have off : 0≤(c^2-r^2)*(b^n-a^n) := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.le ord _))
    (sub_nonneg.mpr (pow_le_pow_left₀ pa.le le _))
  change -(a^n*(t^2-c^2+r^2))/(2*t^2*(c*a))+ -(b^n*(t^2-r^2+c^2))/(2*t^2*(r*b))<0
  rw [←eq,←add_div]
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith only [off,mul_pos (sq_pos_of_pos ht) (add_pos (pow_pos pa n) (pow_pos pb n))]

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real
def coneWeight (q s y : ℝ) : ℝ :=
  if s^2+y^2<1 ∧ q*√(s^2+y^2)≤s then 1 else 0
def halfDisk (n : ℕ) (q : ℝ) (z : ℝ×ℝ) : ℝ :=
  if 0<z.2 then z.2^n*coneWeight q z.1 z.2 else 0
def radialFactor (n : ℕ) : ℝ := ∫ r in Ioo (0:ℝ) 1, r^(n+1)
theorem cut_angle_iff {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) (q : ℝ) :
    q≤cos θ ↔ θ≤arccos q := by
  constructor
  · intro le
    simpa [arccos_cos hθ.1.le hθ.2.le] using arccos_le_arccos le
  · intro le
    by_cases low : q < -1
    · exact low.le.trans (neg_one_le_cos _)
    have high : q≤1 := by
      by_contra! bad
      rw [arccos_eq_zero.mpr bad.le] at le
      exact (not_lt_of_ge le) hθ.1
    rw [←cos_arccos (le_of_not_gt low) high]
    exact strictAntiOn_cos.antitoneOn ⟨hθ.1.le,hθ.2.le⟩ ⟨arccos_nonneg _,arccos_le_pi _⟩ le

theorem polar_halfDisk (n : ℕ) (q : ℝ) {r θ : ℝ} (hr : 0<r) (ht : θ∈Ioo (-π) π) :
    r*halfDisk n q (r*cos θ,r*sin θ) =
    (Ioo (0:ℝ) 1).indicator (fun r => r^(n+1)) r *
      (Ioc (0:ℝ) (arccos q)).indicator (fun θ => sin θ^n) θ := by
  have eq : (r*cos θ)^2+(r*sin θ)^2=r^2 := by
    rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  have cut : r^2<1 ↔ r<1 := by
    constructor
    · intro h; nlinarith [sq_nonneg (r-1)]
    · intro h; nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0<1+r)]
  by_cases pos : 0<θ
  · have hs := sin_pos_of_pos_of_lt_pi pos ht.2
    have mulcut : q*r≤r*cos θ ↔ q≤cos θ := by rw [mul_comm q,mul_le_mul_iff_right₀ hr]
    simp only [halfDisk,coneWeight,mul_pos hr hs,if_true,eq,sqrt_sq hr.le,cut,mulcut,cut_angle_iff ⟨pos,ht.2⟩,Set.indicator,Set.mem_Ioo,Set.mem_Ioc,hr,pos,true_and]
    by_cases small : r<1 <;> by_cases angle : θ≤arccos q <;> simp [small,angle,mul_pow,pow_succ] <;> ring
  · have neg : sin θ≤0 := by
      have h := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr (le_of_not_gt pos)) (by linarith [ht.1] : -θ≤π)
      simpa using h
    have Nope := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le neg)
    simp [halfDisk,Nope,indicator_of_notMem (show θ∉Ioc (0:ℝ) (arccos q) from fun h => pos h.1)]

theorem halfDisk_integral (n : ℕ) (q : ℝ) :
    (∫ z,halfDisk n q z)=radialFactor n*capArea n (arccos q) := by
  rw [←integral_comp_polarCoord_symm]
  change (∫ z in Ioi (0:ℝ) ×ˢ Ioo (-π) π,z.1*halfDisk n q (z.1*cos z.2,z.1*sin z.2))=_
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun z hz => polar_halfDisk n q hz.1 hz.2),setIntegral_prod_mul]
  rw [setIntegral_indicator measurableSet_Ioo,setIntegral_indicator measurableSet_Ioc]
  have rad : Ioi (0:ℝ) ∩ Ioo 0 1=Ioo 0 1 := inter_eq_right.mpr (fun _ h => h.1)
  have angles : Ioo (-π) π ∩ Ioc (0:ℝ) (arccos q) =ᵐ[volume] Ioc 0 (arccos q) := by
    filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:= -π) (b:=π)] with θ a
    change (θ∈Ioo (-π) π ∧ θ∈Ioc 0 (arccos q)) = (θ∈Ioc 0 (arccos q))
    apply propext; refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rw [a]; exact ⟨(neg_lt_zero.mpr pi_pos).trans h.1,h.2.trans (arccos_le_pi _)⟩
  rw [rad,setIntegral_congr_set angles,capArea,intervalIntegral.integral_of_le (arccos_nonneg _)]
  rfl

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real Metric
abbrev Transverse (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev Ambient (n : ℕ) := WithLp 2 (ℝ×Transverse n)
def cones (q : ℝ) (s y : ℝ) : Prop := s^2+y^2<1 ∧ q*√(s^2+y^2)≤s
theorem cone_meas {W : Type*} [MeasurableSpace W] {f g : W→ℝ}
    (hf : Measurable f) (hg : Measurable g) (q : ℝ) : MeasurableSet {z | cones q (f z) (g z)} :=
  (measurableSet_lt ((hf.pow_const 2).add (hg.pow_const 2)) measurable_const).inter
    (measurableSet_le (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((hf.pow_const 2).add (hg.pow_const 2)))) hf)
theorem cone_bound {q s y : ℝ} (h : cones q s y) : s∈Icc (-1:ℝ) 1 ∧ y∈Icc (-1:ℝ) 1 := by
  have lt := h.1
  constructor <;> constructor <;> nlinarith [sq_nonneg (s-1),sq_nonneg (s+1),sq_nonneg (y+1),sq_nonneg (y-1),sq_nonneg s,sq_nonneg y]
theorem cone_integrable (n : ℕ) (q : ℝ) :
    Integrable (fun z : ℝ×Transverse n => coneWeight q z.1 ‖z.2‖) := by
  let A := {z : ℝ×Transverse n | cones q z.1 ‖z.2‖}
  have am : MeasurableSet A := cone_meas measurable_fst measurable_snd.norm q
  let K := Icc (-1:ℝ) 1 ×ˢ closedBall (0 : Transverse n) 1
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall ..)
  have sub : A⊆K := by
    intro z hz
    obtain ⟨x,y⟩ := cone_bound hz
    exact ⟨x,by simpa using y.2⟩
  have eq : (fun z : ℝ×Transverse n => coneWeight q z.1 ‖z.2‖)=A.indicator (fun _ => (1:ℝ)) := by
    funext z; by_cases h : cones q z.1 ‖z.2‖ <;> unfold cones at h <;> simp [A,coneWeight,Set.indicator,cones,h]
  rw [eq]
  exact (((continuous_const (y:=(1:ℝ))).continuousOn.integrableOn_compact (μ:=volume) hc).mono_set sub).integrable_indicator am
theorem halfDisk_integrable (n : ℕ) (q : ℝ) : Integrable (halfDisk n q) := by
  let A := {z : ℝ×ℝ | 0<z.2 ∧ cones q z.1 z.2}
  have am : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (cone_meas measurable_fst measurable_snd q)
  have sub : A⊆Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := fun z hz => cone_bound hz.2
  have eq : halfDisk n q=A.indicator (fun z => z.2^n) := by
    funext z
    by_cases hp : 0<z.2 <;> by_cases h : cones q z.1 z.2 <;>
      simp [halfDisk,coneWeight,Set.indicator,A,hp,h,cones] at *
  rw [eq]
  exact (((continuous_snd.pow n).continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)).mono_set sub).integrable_indicator am

def capConstant (n : ℕ) := ((n+1:ℕ):ℝ)*volume.real (ball (0:Transverse n) 1)*radialFactor n
def axisMass (n : ℕ) (q : ℝ) := ∫ z : ℝ×Transverse n, coneWeight q z.1 ‖z.2‖
theorem axisMass_eq (n : ℕ) (q : ℝ) : axisMass n q=capConstant n*capArea n (arccos q) := by
  have line (s : ℝ) :
      (∫ v : Transverse n, coneWeight q s ‖v‖) =
      (((n+1:ℕ):ℝ)*volume.real (ball (0:Transverse n) 1)) * ∫ y,halfDisk n q (s,y) := by
    rw [MeasureTheory.integral_fun_norm_addHaar volume (coneWeight q s)]
    have eq : (fun y : ℝ => halfDisk n q (s,y))=(Ioi (0:ℝ)).indicator (fun y => y^n*coneWeight q s y) := rfl
    rw [eq,integral_indicator measurableSet_Ioi]
    simp [finrank_euclideanSpace_fin,smul_eq_mul,mul_assoc]
  unfold axisMass capConstant
  rw [Measure.volume_eq_prod ℝ (Transverse n),integral_prod _ (by simpa only [←Measure.volume_eq_prod] using cone_integrable n q)]
  simp_rw [line]
  rw [integral_const_mul,←integral_prod _ (by simpa only [←Measure.volume_eq_prod] using halfDisk_integrable n q),←Measure.volume_eq_prod,halfDisk_integral]; ring

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open MeasureTheory Real Metric Set
open scoped InnerProductSpace
def axis (n : ℕ) (c : ℝ) : Ambient n := WithLp.toLp 2 (c,0)
theorem norm_axis (n : ℕ) (c : ℝ) : ‖axis n c‖=|c| := by
  have := WithLp.prod_norm_sq_eq_of_L2 (axis n c)
  change ‖axis n c‖^2 = ‖c‖^2+‖(0:Transverse n)‖^2 at this
  simpa [Real.norm_eq_abs] using (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp (by simpa [Real.norm_eq_abs] using this)
def direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) := ‖z‖⁻¹ • z
theorem direction_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} (hz : z≠0) :
    ‖direction z‖=1 := by simp [direction,norm_smul,norm_ne_zero_iff.mpr hz]
def hit {n : ℕ} (m : Ambient n) (r t : ℝ) (z : Ambient n) : ℝ :=
  if ‖z‖<1 ∧ ‖t • direction z-m‖≤r then 1 else 0
def capMass {n : ℕ} (m : Ambient n) (r t : ℝ) := ∫ z,hit m r t z
def ballMass (n : ℕ) := volume.real (ball (0:Ambient n) 1)
theorem hit_rotate {n : ℕ} (T : Ambient n ≃ₗᵢ[ℝ] Ambient n) (m z : Ambient n) (r t : ℝ) :
    hit (T m) r t (T z)=hit m r t z := by
  simp only [hit,direction,T.norm_map,←T.map_smul,←T.map_sub]
  rfl
theorem cap_rotate {n : ℕ} (T : Ambient n ≃ₗᵢ[ℝ] Ambient n) (m : Ambient n) (r t : ℝ) :
    capMass (T m) r t=capMass m r t := by
  unfold capMass
  rw [←T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => hit_rotate ..)
theorem axial_criterion {n : ℕ} {z : Ambient n} (hz : z≠0) {c r t : ℝ} (hc : 0<c) (hr : 0≤r) (ht : 0<t) :
    ‖t • direction z-axis n c‖≤r ↔ cutCos c r t*‖z‖≤(WithLp.ofLp z).1 := by
  have zn : 0<‖z‖ := norm_pos_iff.mpr hz
  have inn : ⟪z,axis n c⟫_ℝ=(WithLp.ofLp z).1*c := by
    simp [WithLp.prod_inner_apply,axis,Real.inner_apply,mul_comm]
  rw [←sq_le_sq₀ (norm_nonneg _) hr,norm_sub_sq_real,norm_smul,direction_norm hz,norm_axis,
    Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hc,mul_one,real_inner_smul_left,direction,real_inner_smul_left,inn]
  unfold cutCos
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  constructor <;> intro h
  · have := mul_le_mul_of_nonneg_right h zn.le
    field_simp [zn.ne'] at this
    nlinarith
  · apply (le_of_mul_le_mul_right _ zn)
    field_simp [zn.ne']
    nlinarith

theorem cap_axis {n : ℕ} {c r t : ℝ} (hc : 0<c) (hr : 0≤r) (ht : 0<t) :
    capMass (axis n c) r t=axisMass n (cutCos c r t) := by
  unfold capMass axisMass
  have mp := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (Transverse n)
  rw [←mp.integral_comp (MeasurableEquiv.toLp 2 (ℝ×Transverse n)).symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:Ambient n)] with z hz
  have ns := WithLp.prod_norm_sq_eq_of_L2 z
  change ‖z‖^2 = ‖(WithLp.ofLp z).1‖^2+‖(WithLp.ofLp z).2‖^2 at ns
  rw [Real.norm_eq_abs,sq_abs] at ns
  change hit (axis n c) r t z=coneWeight _ (WithLp.ofLp z).1 ‖(WithLp.ofLp z).2‖
  simp only [hit,coneWeight,←ns,Real.sqrt_sq (norm_nonneg _),axial_criterion hz hc hr ht]
  have ball : ‖z‖^2<1 ↔ ‖z‖<1 := by
    constructor
    · intro h; nlinarith [sq_nonneg (‖z‖-1)]
    · intro h; nlinarith [mul_pos (sub_pos.mpr h) (by linarith [norm_nonneg z] : 0<1+‖z‖)]
  simp only [ball]

theorem cap_eval {n : ℕ} (m : Ambient n) {r t : ℝ} (hm : m≠0) (hr : 0≤r) (ht : 0<t) :
    capMass m r t=capConstant n*capArea n (opening ‖m‖ r t) := by
  let a := axis n ‖m‖
  let T := (ℝ ∙ (m-a))ᗮ.reflection
  have e : T m=a := Submodule.reflection_sub (by simp [a,norm_axis])
  rw [←cap_rotate T m r t,e,cap_axis (norm_pos_iff.mpr hm) hr ht,axisMass_eq]
  rfl

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set Real
theorem area_small (n : ℕ) {r c t : ℝ} (hr : 0<r) (hc : 0<c) (ht : 0<t) (small : t≤c-r) :
    pairedArea n c r t=capArea n π := by
  have one : 1≤cutCos c r t := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤c-t-r by linarith) (show 0≤c-t+r by linarith)]
  have neg : cutCos r c t≤ -1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤c-t-r by linarith) (show 0≤c+t+r by linarith)]
  simp [pairedArea,opening,arccos_eq_zero.mpr one,arccos_eq_pi.mpr neg,capArea]
theorem area_large (n : ℕ) {r c t : ℝ} (hr : 0<r) (hc : 0<c) (ht : 0<t) (large : c+r≤t) :
    pairedArea n c r t=0 := by
  have cut {a b : ℝ} (ha : 0<a) (hb : 0<b) (ab : a+b≤t) : 1≤cutCos a b t := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤t-a-b by linarith) (show 0≤t-a+b by linarith)]
  simp [pairedArea,opening,arccos_eq_zero.mpr (cut hc hr large),arccos_eq_zero.mpr (cut hr hc (by linarith)),capArea]
theorem area_nonneg (n : ℕ) (c r t : ℝ) : 0≤pairedArea n c r t :=
  add_nonneg (cap_nonneg _ ⟨arccos_nonneg _,arccos_le_pi _⟩) (cap_nonneg _ ⟨arccos_nonneg _,arccos_le_pi _⟩)
theorem area_upper (n : ℕ) {r c t : ℝ} (hr : 0<r) (hc : 0<c) (ht : 0<t) (ord : r≤c) :
    pairedArea n c r t≤capArea n π := by
  by_cases small : t≤c-r
  · exact (area_small n hr hc ht small).le
  have sum : 0≤cutCos c r t+cutCos r c t := by
    have prod : 0≤(c+r)*(t-(c-r))*(t+(c-r)) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith [lt_of_not_ge small])) (by linarith)
    unfold cutCos; field_simp [ht.ne',hr.ne',hc.ne'] <;> nlinarith
  have ar : opening r c t≤π-opening c r t := by
    unfold opening; rw [←arccos_neg]; exact arccos_le_arccos (by linarith)
  have range (a b : ℝ) : opening a b t∈Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have bound := cap_mono n (range r c) (show π-opening c r t∈Icc (0:ℝ) π from
    ⟨sub_nonneg.mpr (range c r).2,sub_le_self _ (range c r).1⟩) ar
  unfold pairedArea; linarith [cap_reflect n (opening c r t)]

theorem paired_cap_antitone (n : ℕ) {c r : ℝ} (hc : 0<c) (hr : 0<r) :
    AntitoneOn (pairedArea n c r) (Ioi 0) := by
  suffices direct : ∀ (c r : ℝ), 0<r → r≤c → AntitoneOn (pairedArea n c r) (Ioi 0) by
    rcases le_total r c with h|h
    · exact direct c r hr h
    · have eq : pairedArea n c r = pairedArea n r c := funext (fun t => add_comm _ _)
      rw [eq]; exact direct r c hc h
  intro c r hr ord
  have hc := hr.trans_le ord
  have inside : AntitoneOn (pairedArea n c r) (Ioo (c-r) (c+r)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo ..)
    · apply continuousOn_of_forall_continuousAt
      intro t h
      obtain ⟨_,der,_⟩ := interior_decreases n hc hr ord (by linarith [h.1]) h.1 h.2
      exact der.continuousAt
    · intro t h
      have hi := interior_subset h
      obtain ⟨_,der,_⟩ := interior_decreases n hc hr ord (by linarith [hi.1]) hi.1 hi.2
      exact der.differentiableAt.differentiableWithinAt
    · intro t h
      have hi := interior_subset h
      obtain ⟨_,der,neg⟩ := interior_decreases n hc hr ord (by linarith [hi.1]) hi.1 hi.2
      rw [der.deriv]; exact neg.le
  intro x hx y hy le
  by_cases low : x≤c-r
  · rw [area_small n hr hc hx low]; exact area_upper n hr hc hy ord
  by_cases top : c+r≤y
  · rw [area_large n hr hc hy top]; exact area_nonneg ..
  exact inside ⟨lt_of_not_ge low,le.trans_lt (lt_of_not_ge top)⟩ ⟨(lt_of_not_ge low).trans_le le,lt_of_not_ge top⟩ le

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real Metric
theorem capConstant_nonneg (n : ℕ) : 0≤capConstant n := by
  have rad : 0≤radialFactor n := by
    apply setIntegral_nonneg measurableSet_Ioo; intro x hx; exact pow_nonneg hx.1.le _
  exact mul_nonneg (mul_nonneg (by positivity) (measureReal_nonneg)) rad
theorem baseIntegral (n : ℕ) : (∫ z : Ambient n, if ‖z‖<1 then (1:ℝ) else 0)=ballMass n := by
  convert integral_indicator_one (μ:=volume) (s:=ball (0:Ambient n) 1) measurableSet_ball using 1
  congr 1; funext z; simp [Set.indicator,Metric.mem_ball]
  rfl
theorem cap_at_zero {n : ℕ} (m : Ambient n) (r : ℝ) :
    capMass m r 0=if ‖m‖≤r then ballMass n else 0 := by
  unfold capMass
  by_cases h : ‖m‖≤r <;> simp [hit,h,baseIntegral]
theorem cap_center {n : ℕ} {t r : ℝ} (ht : 0<t) :
    capMass (0:Ambient n) r t=if t≤r then ballMass n else 0 := by
  have eq : capMass (0:Ambient n) r t = ∫ z : Ambient n, if ‖z‖<1 ∧ t≤r then (1:ℝ) else 0 := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:Ambient n)] with z ne
    simp [hit,norm_smul,direction_norm ne,abs_of_pos ht]
  rw [eq]; by_cases h : t≤r <;> simp [h,baseIntegral]
theorem cap_point {n : ℕ} {m : Ambient n} (hm : m≠0) {t : ℝ} (ht : 0<t) :
    capMass m 0 t=0 := by
  rw [cap_eval m hm le_rfl ht]
  have ge : 1≤cutCos ‖m‖ 0 t := by
    apply (le_div_iff₀ (by positivity [norm_pos_iff.mpr hm])).mpr
    nlinarith [sq_nonneg (‖m‖-t)]
  simp [opening,arccos_eq_zero.mpr ge,capArea]
theorem cap_total (n : ℕ) : capConstant n*capArea n π=ballMass n := by
  let a := axis n 1
  have size : ‖a‖=1 := by simp [a,norm_axis]
  have ca := cap_eval a (show a≠0 by intro e; simpa [e] using size) (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)<1)
  have neg : cutCos 1 3 1≤ -1 := by norm_num [cutCos]
  rw [opening,size,arccos_eq_pi.mpr neg] at ca
  rw [←ca,capMass,←baseIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:Ambient n)] with z ne
  have bd := norm_sub_le (direction z) a
  rw [direction_norm ne,size] at bd
  simp [hit,show ‖direction z-a‖≤3 by linarith]
def both {n : ℕ} (m d : Ambient n) (t : ℝ) := capMass m ‖d‖ t+capMass d ‖m‖ t
theorem both_comm {n : ℕ} (m d : Ambient n) : both m d=both d m := funext fun _ => add_comm _ _
theorem both_upper {n : ℕ} (m d : Ambient n) {t : ℝ} (ht : 0<t) : both m d t≤ballMass n := by
  suffices sorted : ∀ (m d : Ambient n), ‖d‖≤‖m‖ → both m d t≤ballMass n by
    rcases le_total ‖d‖ ‖m‖ with h|h
    · exact sorted m d h
    · rw [both_comm]; exact sorted d m h
  intro m d h
  by_cases hm : m=0
  · have hd : d=0 := norm_le_zero_iff.mp (by simpa [hm] using h)
    simp [both,hm,hd,cap_center ht,not_le_of_gt ht,ballMass]
  by_cases hd : d=0
  · simp only [hd,both,norm_zero,cap_point hm ht,cap_center ht,zero_add]
    split <;> simp [ballMass]
  rw [both,cap_eval m hm (norm_nonneg _) ht,cap_eval d hd (norm_nonneg _) ht,←mul_add,←cap_total]
  exact mul_le_mul_of_nonneg_left (area_upper n (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hm) ht h) (capConstant_nonneg _)
theorem both_antitone {n : ℕ} (m d : Ambient n) : AntitoneOn (both m d) (Ici 0) := by
  intro x hx y hy le
  rcases eq_or_lt_of_le le with rfl|lt
  · exact le_rfl
  have yp : 0<y := hx.trans_lt lt
  rcases eq_or_lt_of_le hx with eq|xp
  · subst x
    apply (both_upper m d yp).trans
    unfold both; rw [cap_at_zero,cap_at_zero]
    rcases le_total ‖m‖ ‖d‖ with h|h <;> split_ifs <;> simp_all [ballMass,measureReal_nonneg]
  suffices a : ∀ (m d : Ambient n), ‖d‖≤‖m‖ → both m d y≤both m d x by
    rcases le_total ‖d‖ ‖m‖ with h|h
    · exact a m d h
    · rw [both_comm m d]; exact a d m h
  intro m d h
  by_cases hm : m=0
  · have hd : d=0 := norm_le_zero_iff.mp (by simpa [hm] using h)
    simp [both,hm,hd,cap_center xp,cap_center yp,not_le_of_gt xp,not_le_of_gt yp]
  by_cases hd : d=0
  · simp only [hd,both,norm_zero,cap_point hm xp,cap_point hm yp,cap_center xp,cap_center yp,zero_add]
    by_cases h : y≤‖m‖
    · simp [h,le.trans h]
    · simp [h]; split <;> simp [ballMass]
  simp only [both,cap_eval m hm (norm_nonneg _) yp,cap_eval m hm (norm_nonneg _) xp,cap_eval d hd (norm_nonneg _) xp,cap_eval d hd (norm_nonneg _) yp,←mul_add]
  exact mul_le_mul_of_nonneg_left (paired_cap_antitone n (norm_pos_iff.mpr hm) (norm_pos_iff.mpr hd) xp yp le) (capConstant_nonneg _)

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open MeasureTheory Set Real Metric
open scoped InnerProductSpace
/-- The scalar axis and its orthogonal complement form a real Euclidean space of dimension n+2. -/
theorem ambient_finrank (n : ℕ) : Module.finrank ℝ (Ambient n)=n+2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ×Transverse n)).finrank_eq,Module.finrank_prod]
  simp [Transverse]; omega
abbrev Ends (n : ℕ) := Ambient n×Ambient n
def mid {n : ℕ} (p : Ends n) := (1/2:ℝ) • (p.1+p.2)
def delta {n : ℕ} (p : Ends n) := (1/2:ℝ) • (p.1-p.2)
def covered {n : ℕ} (x : Ambient n) (p : Ends n) : ℝ := if ‖x-mid p‖≤‖delta p‖ then 1 else 0
def depthOf {n : ℕ} (μ : Measure (Ambient n)) (x : Ambient n) :=
  (μ.prod μ).real {p : Ends n | ⟪p.1-x,p.2-x⟫_ℝ≤0}
def invariantLaw {n : ℕ} (μ : Measure (Ambient n)) :=
  ∀ T : Ambient n ≃ₗᵢ[ℝ] Ambient n, MeasurePreserving T μ μ
theorem diameter_identity {n : ℕ} (x : Ambient n) (p : Ends n) :
    ‖x-mid p‖^2-‖delta p‖^2=⟪p.1-x,p.2-x⟫_ℝ := by
  simp only [←real_inner_self_eq_norm_sq,mid,delta,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_add_left]
  rw [real_inner_comm p.1 x,real_inner_comm p.2 x,real_inner_comm p.1 p.2]; ring
theorem coverage_iff {n : ℕ} (x : Ambient n) (p : Ends n) :
    ‖x-mid p‖≤‖delta p‖ ↔ ⟪p.1-x,p.2-x⟫_ℝ≤0 := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),←diameter_identity,sub_nonpos]
theorem depth_integral {n : ℕ} (μ : Measure (Ambient n)) (x : Ambient n) :
    depthOf μ x=∫ p,covered x p ∂μ.prod μ := by
  let A := {p : Ends n | ⟪p.1-x,p.2-x⟫_ℝ≤0}
  have am : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  rw [depthOf,←integral_indicator_one am]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro p
  by_cases h : ⟪p.1-x,p.2-x⟫_ℝ≤0 <;> simp [A,covered,coverage_iff,h,Set.indicator]
theorem depth_radial {n : ℕ} {μ : Measure (Ambient n)} [IsProbabilityMeasure μ] (inv : invariantLaw μ)
    {x y : Ambient n} (h : ‖x‖=‖y‖) : depthOf μ x=depthOf μ y := by
  let T := (ℝ ∙ (x-y))ᗮ.reflection
  have eq : T x=y := Submodule.reflection_sub h
  let P := T.toMeasurableEquiv.prodCongr T.toMeasurableEquiv
  have mp : MeasurePreserving P (μ.prod μ) (μ.prod μ) := (inv T).prod (inv T)
  rw [depth_integral,depth_integral,←mp.integral_comp P.measurableEmbedding (covered y)]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro p
  change covered x p=covered y (T p.1,T p.2)
  unfold covered mid delta
  simp only [←eq,←T.map_add,←T.map_sub,←T.map_smul,T.norm_map]

def trial (n : ℕ) := volume.restrict (ball (0:Ambient n) 1)
instance (n : ℕ) : IsFiniteMeasure (trial n) := ⟨by simp [trial,measure_ball_lt_top]⟩
theorem cap_restrict {n : ℕ} (p : Ends n) (t : ℝ) :
    capMass (mid p) ‖delta p‖ t=∫ z,covered (t • direction z) p ∂trial n := by
  unfold capMass trial
  rw [←integral_indicator measurableSet_ball]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro z
  by_cases h : ‖z‖<1 <;> simp [hit,covered,Set.indicator,Metric.mem_ball,h]
theorem joint_integrable {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun w : Ends n×Ambient n => covered (t • direction w.2) w.1) ((μ.prod μ).prod (trial n)) := by
  refine Integrable.of_bound ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    unfold covered; apply Measurable.ite (measurableSet_le ?_ ?_) measurable_const measurable_const <;> simp only [mid,delta,direction] <;> fun_prop
  · apply Filter.Eventually.of_forall; intro w; unfold covered; split <;> norm_num
theorem cap_integrable {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun p : Ends n => capMass (mid p) ‖delta p‖ t) (μ.prod μ) := by
  simp_rw [cap_restrict]
  exact (joint_integrable μ t).integral_prod_left
theorem cap_average {n : ℕ} {μ : Measure (Ambient n)} [IsProbabilityMeasure μ] (inv : invariantLaw μ)
    (x : Ambient n) :
    (∫ p : Ends n,capMass (mid p) ‖delta p‖ ‖x‖ ∂μ.prod μ)=ballMass n*depthOf μ x := by
  simp_rw [cap_restrict]
  rw [integral_integral_swap (joint_integrable μ ‖x‖)]
  simp_rw [←depth_integral]
  calc
    _ = ∫ _ : Ambient n, depthOf μ x ∂trial n := by
      apply integral_congr_ae
      filter_upwards [(show ∀ᵐ z ∂trial n, z≠(0:Ambient n) from ae_restrict_of_ae (volume.ae_ne _))] with z ne
      exact depth_radial inv (by simp [norm_smul,direction_norm ne])
    _ = _ := by simp [trial,ballMass,measureReal_def]
theorem cap_flip {n : ℕ} {μ : Measure (Ambient n)} [IsProbabilityMeasure μ] (inv : invariantLaw μ) (t : ℝ) :
    (∫ p : Ends n,capMass (delta p) ‖mid p‖ t ∂μ.prod μ)=(∫ p : Ends n,capMass (mid p) ‖delta p‖ t ∂μ.prod μ) := by
  let T : Ambient n ≃ₗᵢ[ℝ] Ambient n := LinearIsometryEquiv.neg ℝ
  let P := (MeasurableEquiv.refl (Ambient n)).prodCongr T.toMeasurableEquiv
  have mp : MeasurePreserving P (μ.prod μ) (μ.prod μ) := (MeasurePreserving.id μ).prod (inv T)
  rw [←mp.integral_comp P.measurableEmbedding (fun p => capMass (mid p) ‖delta p‖ t)]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro p
  change capMass (delta p) ‖mid p‖ t=capMass (mid (p.1,-p.2)) ‖delta (p.1,-p.2)‖ t
  simp [delta,mid,sub_eq_add_neg]
theorem flip_integrable {n : ℕ} {μ : Measure (Ambient n)} [IsProbabilityMeasure μ] (inv : invariantLaw μ) (t : ℝ) :
    Integrable (fun p : Ends n => capMass (delta p) ‖mid p‖ t) (μ.prod μ) := by
  let T : Ambient n ≃ₗᵢ[ℝ] Ambient n := LinearIsometryEquiv.neg ℝ
  let P := (MeasurableEquiv.refl (Ambient n)).prodCongr T.toMeasurableEquiv
  have mp : MeasurePreserving P (μ.prod μ) (μ.prod μ) := (MeasurePreserving.id μ).prod (inv T)
  have h := (mp.integrable_comp_emb P.measurableEmbedding).mpr (cap_integrable μ t)
  convert h using 1
  funext p; change capMass (delta p) ‖mid p‖ t=capMass (mid (p.1,-p.2)) ‖delta (p.1,-p.2)‖ t
  simp [delta,mid,sub_eq_add_neg]
theorem double_average {n : ℕ} {μ : Measure (Ambient n)} [IsProbabilityMeasure μ] (inv : invariantLaw μ) (x : Ambient n) :
    (∫ p : Ends n,both (mid p) (delta p) ‖x‖ ∂μ.prod μ)=2*(ballMass n*depthOf μ x) := by
  unfold both
  rw [integral_add (cap_integrable μ _) (flip_integrable inv _),cap_flip inv,cap_average inv]; ring

/-- For an arbitrary rotationally invariant probability law in dimension n+2, diameter-ball
depth with independent endpoints is nonincreasing in the query's distance from the origin. -/
theorem spherically_nonincreasing {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    (inv : invariantLaw μ) {x y : Ambient n} (le : ‖x‖≤‖y‖) : depthOf μ y≤depthOf μ x := by
  have integ (t : ℝ) := (cap_integrable μ t).add (flip_integrable inv t)
  have cmp := integral_mono (f:=fun p : Ends n => both (mid p) (delta p) ‖y‖)
    (g:=fun p : Ends n => both (mid p) (delta p) ‖x‖) (integ _) (integ _)
    (fun p => both_antitone (mid p) (delta p) (norm_nonneg _) (norm_nonneg _) le)
  rw [double_average inv,double_average inv] at cmp
  have hp : 0<ballMass n := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact (le_of_mul_le_mul_left ((le_of_mul_le_mul_left cmp (by norm_num : (0:ℝ)<2))) hp)

end DiameterDiskDepth
end
