module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Metric
open scoped ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
def profile (a b : ℝ) (r : ℝ) := (1+r^b)^(-a)
def exponent (n : ℕ) (a b : ℝ) := a*b-(n+1)
def radialIntegrand (n : ℕ) (a b t r : ℝ) := r^n*(r^t*profile a b r)

theorem compare_tail (n : ℕ) {a b : ℝ} (a0 : 0<a) (b0 : 0<b) (t : ℝ) {r : ℝ} (hr : 1≤r) :
    (2:ℝ)^(-a)*r^((n:ℝ)+t-a*b) ≤ radialIntegrand n a b t r ∧
    radialIntegrand n a b t r ≤ r^((n:ℝ)+t-a*b) := by
  have rp : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hb : 1≤r^b := Real.one_le_rpow hr b0.le
  have hp : 0<r^b := Real.rpow_pos_of_pos rp _
  have f0 : (2:ℝ)^(-a)*(r^b)^(-a)≤profile a b r := by
    rw [←Real.mul_rpow (by norm_num) hp.le]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have f1 : profile a b r ≤ (r^b)^(-a) := Real.rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)
  have ex : r^((n:ℝ)+t-a*b)=r^n*(r^t*(r^b)^(-a)) := by
    rw [←Real.rpow_mul rp.le,←Real.rpow_natCast,←Real.rpow_add rp,←Real.rpow_add rp];congr 1;ring
  rw [ex];unfold radialIntegrand
  have t0 : 0≤r^n*r^t := by positivity
  constructor
  · calc _ = (r^n*r^t)*((2:ℝ)^(-a)*(r^b)^(-a)) := by ring
         _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left f0 t0
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left f1 t0

theorem measurable_radial (n : ℕ) (a b t : ℝ) : Measurable (radialIntegrand n a b t) := by
  unfold radialIntegrand profile;fun_prop

theorem tail_integrable_iff (n : ℕ) {a b : ℝ} (a0 : 0<a) (b0 : 0<b) (t : ℝ) :
    IntegrableOn (radialIntegrand n a b t) (Ioi 1) ↔ t<exponent n a b := by
  let e := (n:ℝ)+t-a*b
  have comp := @compare_tail n a b a0 b0 t
  have aep : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)),1<r := ae_restrict_mem measurableSet_Ioi
  have iff : IntegrableOn (fun r : ℝ => r^e) (Ioi 1) ↔ e < -1 := integrableOn_Ioi_rpow_iff zero_lt_one
  constructor
  · intro h
    suffices hi : IntegrableOn (fun r : ℝ => r^e) (Ioi 1) by have := iff.mp hi;unfold e exponent at *;linarith
    let k := (2:ℝ)^(-a)
    have k0 : 0<k := Real.rpow_pos_of_pos (by norm_num) _
    apply Integrable.mono' (h.const_mul k⁻¹) (by fun_prop)
    filter_upwards [aep] with r hr
    have rp : 0<r := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg rp.le _),←div_eq_inv_mul]
    apply (le_div_iff₀ k0).mpr
    simpa [k,e,mul_comm] using (comp hr.le).1
  · intro ht
    have hi := iff.mpr (by unfold exponent at ht;unfold e;linarith)
    apply hi.mono' (measurable_radial ..).aestronglyMeasurable
    filter_upwards [aep] with r hr
    have rp : 0<r := by linarith
    have hpos : 0≤radialIntegrand n a b t r := by unfold radialIntegrand profile; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hpos];exact (comp hr.le).2

theorem power_moment_iff (n : ℕ) {a b t : ℝ} (a0 : 0<a) (b0 : 0<b) (ht : 0≤t) :
    Integrable (fun x : Space n => ‖x‖^t * profile a b ‖x‖) ↔ t < exponent n a b := by
  rw [integrable_fun_norm_addHaar (E:=Space n) volume (f:=fun r => r^t*profile a b r)]
  change IntegrableOn (fun r : ℝ => r^(Module.finrank ℝ (Space n)-1) • (r^t*profile a b r)) (Ioi 0) ↔ _
  simp only [finrank_euclideanSpace_fin,Nat.add_sub_cancel,smul_eq_mul]
  change IntegrableOn (radialIntegrand n a b t) (Ioi 0) ↔ _
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integrableOn_union,tail_integrable_iff n a0 b0 t]
  suffices h : IntegrableOn (radialIntegrand n a b t) (Ioc 0 1) by simp [h]
  suffices h : IntegrableOn (radialIntegrand n a b t) (Icc 0 1) by exact h.mono_set Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  unfold radialIntegrand
  apply ContinuousOn.mul (continuousOn_id.pow n)
  apply ContinuousOn.mul (continuous_rpow_const ht).continuousOn
  unfold profile
  apply ContinuousOn.rpow_const (continuousOn_const.add (continuous_rpow_const b0.le).continuousOn)
  intro x hx;left
  change 1+x^b≠0
  have h := Real.rpow_nonneg hx.1 b
  linarith

end PowerTail

namespace PowerTail
open MeasureTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

theorem log_chord {R r : ℝ} (hr : 0≤r) (hR : 1≤R) (hle : r≤R) :
    (r/R)*Real.log R ≤ Real.log (1+r) := by
  have rp : 0<R := by linarith
  have h : 0≤r/R := div_nonneg hr rp.le
  have h1 : r/R≤1 := (div_le_one rp).mpr hle
  have hx := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ)∈Ioi 0 by norm_num)
    (show (1+R)∈Ioi 0 by change (0:ℝ)<1+R;linarith)
    (show 0≤1-r/R by linarith) h (by ring)
  have e : (1-r/R)*1+(r/R)*(1+R)=1+r := by field_simp;ring
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add,e] at hx
  apply le_trans _ hx
  apply mul_le_mul_of_nonneg_left _ h
  exact Real.log_le_log rp (by linarith)

def coord {n : ℕ} (x : Space n) := x.ofLp 0
theorem coord_meas (n : ℕ) : Measurable (@coord n) := by
  exact ((PiLp.continuous_apply 2 _ (0 : Fin (n+1)))).measurable

theorem coord_le {n : ℕ} (x : Space n) : coord x≤‖x‖ := by
  exact (le_abs_self _).trans (PiLp.norm_apply_le x (0 : Fin (n+1)))

def radius (k : ℕ) : ℝ := k+1
def tilt (γ c : ℝ) (k : ℕ) {n : ℕ} (x : Space n) :=
  if ‖x‖≤radius k ∧ c≤coord x then Real.exp (γ*(Real.log (radius k)/radius k)*coord x) else 0

theorem tilt_meas (n : ℕ) (γ c : ℝ) (k : ℕ) : Measurable (@tilt γ c k n) := by
  unfold tilt
  apply Measurable.ite ((measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le measurable_const (coord_meas n)))
  · exact (measurable_const.mul (coord_meas n)).exp
  · exact measurable_const

theorem tilt_nonneg {n : ℕ} (γ c : ℝ) (k : ℕ) (x : Space n) : 0≤tilt γ c k x := by
  unfold tilt;split <;> positivity

theorem tilt_bound {n : ℕ} {γ : ℝ} (hg : 0≤γ) (c : ℝ) (k : ℕ) (x : Space n) :
    tilt γ c k x≤(1+‖x‖)^γ := by
  have rk : 1≤radius k := by unfold radius;norm_num
  have rp : 0<radius k := by linarith
  unfold tilt;split
  · rename_i hx
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have co := coord_le x
    have chord := log_chord (norm_nonneg _) rk hx.1
    have le' : coord x/ radius k * Real.log (radius k) ≤ (‖x‖/radius k)*Real.log (radius k) :=
      mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right rp).mpr co) (Real.log_nonneg rk)
    calc _ = γ*(coord x/radius k*Real.log (radius k)) := by ring
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (le'.trans chord) hg]
  · positivity

theorem tilt_converges {n : ℕ} (γ c : ℝ) (x : Space n) :
    Tendsto (fun k => tilt γ c k x) atTop (𝓝 (if c≤coord x then 1 else 0)) := by
  have rr : Tendsto radius atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_atTop (r:=1) one_pos).tendsto_div_nhds_zero.comp rr
  simp only [Real.rpow_one,Function.comp_def] at h
  have ev := rr.eventually (eventually_ge_atTop ‖x‖)
  by_cases hc : c≤coord x
  · rw [if_pos hc];apply Filter.Tendsto.congr' (f₁:=fun k => Real.exp (γ*(Real.log (radius k)/radius k)*coord x))
      (by filter_upwards [ev] with k hk; simp [tilt,hk,hc])
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp ((h.const_mul γ).mul_const (coord x)))
  · rw [if_neg hc];simp [tilt,hc]

theorem one_add_bound {r s : ℝ} (hr : 0≤r) (hs : 0≤s) :
    (1+r)^s≤(2:ℝ)^s*(1+r^s) := by
  by_cases h : r≤1
  · have h1 := Real.rpow_le_rpow (by linarith : 0≤1+r) (by linarith : 1+r≤2) hs
    nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) s) (Real.rpow_nonneg hr s)]
  · have h1 := Real.rpow_le_rpow (by linarith : 0≤1+r) (by linarith : 1+r≤2*r) hs
    rw [Real.mul_rpow (by norm_num) hr] at h1
    nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) s]

def refDensity {n : ℕ} (a b : ℝ) (x : Space n) := profile a b ‖x‖
def refMeasure (n : ℕ) (a b : ℝ) : Measure (Space n) :=
  volume.withDensity fun x => (Real.toNNReal (refDensity a b x) : ℝ≥0∞)
theorem ref_nonneg {n : ℕ} (a b : ℝ) (x : Space n) : 0≤refDensity a b x := by unfold refDensity profile;positivity
theorem ref_meas (n : ℕ) (a b : ℝ) : Measurable (@refDensity n a b) := by unfold refDensity profile;fun_prop

theorem ref_moment (n : ℕ) {a b s : ℝ} (a0 : 0<a) (b0 : 0<b) (s0 : 0≤s) :
    Integrable (fun x => ‖x‖^s) (refMeasure n a b) ↔ s<exponent n a b := by
  rw [refMeasure,integrable_withDensity_iff_integrable_smul (ref_meas n a b).real_toNNReal]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (ref_nonneg ..),smul_eq_mul]
  simpa only [refDensity,mul_comm] using power_moment_iff n a0 b0 s0

theorem integral_tilt_orders (n : ℕ) {a b γ s : ℝ} (a0 : 0<a) (b0 : 0<b) (g0 : 0<γ) (s0 : 0<s)
    (hs : s*γ < exponent n a b) (c : ℝ) :
    Tendsto (fun k => ∫ x,(tilt γ c k x)^s ∂refMeasure n a b) atTop
      (𝓝 ((refMeasure n a b).real {x | c≤coord x})) := by
  let ν := refMeasure n a b
  let t := s*γ
  have t0 : 0<t := mul_pos s0 g0
  have ic : Integrable (fun _ : Space n => (1:ℝ)) ν := by
    simpa [ν] using (ref_moment n a0 b0 (le_refl 0)).mpr (t0.trans hs)
  have im := (ref_moment n a0 b0 t0.le).mpr hs
  let D := fun x : Space n => (2:ℝ)^t*(1+‖x‖^t)
  have iD : Integrable D ν := (ic.add im).const_mul _
  let A := {x : Space n | c≤coord x}
  have mA : MeasurableSet A := measurableSet_le measurable_const (coord_meas _)
  have val : (∫ x,A.indicator (fun _ => (1:ℝ)) x ∂ν)=ν.real A := by rw [integral_indicator mA];simp
  rw [←val]
  apply tendsto_integral_of_dominated_convergence D
    (fun k => ((tilt_meas ..).pow_const s).aestronglyMeasurable) iD
  · intro k;apply Filter.Eventually.of_forall;intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (tilt_nonneg ..) _)]
    have h := Real.rpow_le_rpow (tilt_nonneg ..) (tilt_bound g0.le c k x) s0.le
    rw [←Real.rpow_mul (by positivity),mul_comm γ s] at h
    exact h.trans (one_add_bound (norm_nonneg x) t0.le)
  · apply Filter.Eventually.of_forall;intro x
    have h := (Real.continuous_rpow_const s0.le).continuousAt.tendsto.comp (tilt_converges γ c x)
    by_cases hx : c≤coord x <;> simpa [A,Set.indicator,hx,Real.zero_rpow s0.ne',Function.comp_def] using h

end PowerTail

namespace PowerTail
open MeasureTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

def capCenter (n : ℕ) (η R : ℝ) : Space n := PiLp.single 2 0 ((1+η)/2*R)
def capRadius (η R : ℝ) := ((1-η)/2)*R
theorem cap_points (n : ℕ) {η R : ℝ} (h : 0<η) (g : η<1) (r : 0<R)
    (x : Space n) (hx : x∈ball (capCenter n η R) (capRadius η R)) : ‖x‖≤R ∧ η*R≤coord x := by
  let c := capCenter n η R
  have d : ‖x-c‖ < capRadius η R := by simpa [dist_eq_norm] using hx
  have c0 : 0≤(1+η)/2*R := by positivity
  have cn : ‖c‖=(1+η)/2*R := by simp [c,capCenter,PiLp.norm_single,abs_of_pos r,abs_of_pos (show 0<1+η by linarith)]
  have hco : coord c=(1+η)/2*R := by simp [coord,c,capCenter]
  have dco : ‖(x-c).ofLp 0‖≤‖x-c‖ := PiLp.norm_apply_le _ _
  have dd : (x-c).ofLp 0=coord x-coord c := rfl
  rw [dd,Real.norm_eq_abs] at dco
  unfold capRadius at d
  constructor
  · have hn : ‖x‖≤‖x-c‖+‖c‖ := by simpa using norm_add_le (x-c) c
    linarith
  · have := (abs_le.mp dco).1
    linarith

theorem cap_volume (n : ℕ) {η R : ℝ} (h : η<1) (r : 0<R) :
    volume.real (ball (capCenter n η R) (capRadius η R)) =
      (((1-η)/2)^(n+1)*volume.real (ball (0 : Space n) 1))*R^(n+1) := by
  have r0 : 0≤capRadius η R := by unfold capRadius;positivity
  rw [Measure.real,Measure.addHaar_ball _ _ r0,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg r0 _)]
  simp [capRadius,Measure.real,finrank_euclideanSpace_fin,mul_pow];ring

theorem tilt_uniform (n : ℕ) {γ : ℝ} (g0 : 0≤γ) (c : ℝ) (k : ℕ) (x : Space n) :
    tilt γ c k x≤Real.exp (γ*Real.log (radius k)) := by
  unfold tilt;split
  · rename_i hx;apply Real.exp_le_exp.mpr
    have hr : 1≤radius k := by unfold radius;norm_num
    have rp : 0<radius k := by linarith
    have le' := (coord_le x).trans hx.1
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le' (div_nonneg (Real.log_nonneg hr) rp.le)) g0
    convert H using 1 <;> field_simp <;> ring
  · positivity

theorem density_integral (n : ℕ) (a b : ℝ) (f : Space n→ℝ) :
    (∫ x,f x ∂refMeasure n a b) = ∫ x,refDensity a b x*f x := by
  rw [refMeasure,integral_withDensity_eq_integral_smul (ref_meas n a b).real_toNNReal]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (ref_nonneg ..),smul_eq_mul]

theorem upper_order_lower_bound (n : ℕ) {a b γ q η : ℝ} (a0 : 0<a) (b0 : 0<b) (hx : 0<exponent n a b)
    (g0 : 0<γ) (q0 : 0<q) (e0 : 0<η) (e1 : η<1) (k : ℕ) {c : ℝ} (hc : c≤η*radius k) :
    ((((1-η)/2)^(n+1)*volume.real (ball (0 : Space n) 1))*(2:ℝ)^(-a)) *
         (radius k)^(q*γ*η-exponent n a b)
      ≤ ∫ x,(tilt γ c k x)^q ∂refMeasure n a b := by
  let R := radius k
  let A := ball (capCenter n η R) (capRadius η R)
  have r1 : 1≤R := by unfold R radius;norm_num
  have rp : 0<R := by linarith
  have rp0 := Real.rpow_pos_of_pos rp b
  have f0 : 0<(2:ℝ)^(-a) := Real.rpow_pos_of_pos (by norm_num) _
  let B := (2:ℝ)^(-a)*R^(-a*b)*R^(q*γ*η)
  let f := fun x : Space n => refDensity a b x*(tilt γ c k x)^q
  have bound (x : Space n) (h : x∈A) : B≤f x := by
    obtain ⟨nr,cc⟩ := cap_points _ e0 e1 rp x h
    have h1 : 1+‖x‖^b ≤ 2*R^b := by
      have := Real.rpow_le_rpow (norm_nonneg x) nr b0.le
      have := Real.one_le_rpow r1 b0.le
      linarith
    have lb := Real.rpow_le_rpow_of_nonpos (by positivity : 0<1+‖x‖^b) h1 (neg_nonpos.mpr a0.le)
    rw [Real.mul_rpow (by norm_num) rp0.le,←Real.rpow_mul rp.le,mul_neg, mul_comm b a] at lb
    have wt : R^(q*γ*η) ≤ (tilt γ c k x)^q := by
      have hin : ‖x‖≤radius k ∧ c≤coord x := ⟨nr,hc.trans cc⟩
      rw [tilt,if_pos hin,Real.rpow_def_of_pos rp,←Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have log0 := Real.log_nonneg r1
      have hh := mul_le_mul_of_nonneg_left cc (show 0≤q*γ*(Real.log R/R) by positivity)
      have nz : radius k≠0 := rp.ne'
      dsimp [R] at hh ⊢;convert hh using 1 <;> field_simp [nz] <;> ring
    rw [←neg_mul] at lb
    exact mul_le_mul lb wt (Real.rpow_nonneg rp.le _) (ref_nonneg ..)
  have iρ : Integrable (@refDensity n a b) := by
    change Integrable (fun x : Space n => profile a b ‖x‖) volume
    simpa only [Real.rpow_zero,one_mul] using (power_moment_iff n a0 b0 (le_refl 0)).mpr hx
  have fi : Integrable f := by
    apply Integrable.mono' (iρ.mul_const ((Real.exp (γ*Real.log R))^q)) ((ref_meas n a b).mul ((tilt_meas ..).pow_const q)).aestronglyMeasurable
    filter_upwards with x
    have nn := ref_nonneg a b x
    have tn := tilt_nonneg γ c k x
    change ‖refDensity a b x*(tilt γ c k x)^q‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg nn (Real.rpow_nonneg tn _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow tn (tilt_uniform n g0.le c k x) q0.le) nn
  have ia : IntegrableOn (fun _ : Space n => B) A := integrableOn_const (by exact measure_ball_lt_top.ne)
  calc
    _ = volume.real A * B := by
      rw [cap_volume n e1 rp]
      unfold B R exponent
      rw [←Real.rpow_natCast (radius k) (n+1),←mul_assoc]
      have e : q*γ*η-(a*b-((n:ℝ)+1))=((n+1:ℕ):ℝ)+(-a*b)+(q*γ*η) := by push_cast;ring
      rw [e,Real.rpow_add rp,Real.rpow_add rp];ring
    _ = ∫ _ in A,B := by simp
    _ ≤ ∫ x in A,f x := setIntegral_mono_on ia fi.integrableOn measurableSet_ball bound
    _ ≤ ∫ x,f x := setIntegral_le_integral fi (Filter.Eventually.of_forall fun x => mul_nonneg (ref_nonneg ..) (Real.rpow_nonneg (tilt_nonneg ..) _))
    _ = _ := (density_integral n a b _).symm

end PowerTail

namespace PowerTail
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal NNReal Topology

theorem finite_ref (n : ℕ) {a b : ℝ} (a0 : 0<a) (b0 : 0<b) (κ : 0<exponent n a b) :
    IsFiniteMeasure (refMeasure n a b) := by
  have hi := (ref_moment n a0 b0 (le_refl 0)).mpr κ
  simpa [integrable_const_iff_isFiniteMeasure one_ne_zero] using hi

theorem equivalent_ref (n : ℕ) (a b : ℝ) :
    volume ≪ refMeasure n a b := by
  apply withDensity_absolutelyContinuous' (ref_meas _ _ _).real_toNNReal.coe_nnreal_ennreal.aemeasurable
  filter_upwards with x
  have h : 0<refDensity a b x := by unfold refDensity profile;positivity
  simpa using h

def reference (n : ℕ) (a b : ℝ) : Measure (Space n) :=
  ((refMeasure n a b) univ)⁻¹ • refMeasure n a b

theorem ref_univ_ne (n : ℕ) (a b : ℝ) : refMeasure n a b univ ≠ 0 := by
  intro h
  have hn := equivalent_ref n a b h
  simpa using hn

theorem reference_probability (n : ℕ) {a b : ℝ} (a0 : 0<a) (b0 : 0<b) (κ : 0<exponent n a b) :
    IsProbabilityMeasure (reference n a b) := by
  letI := finite_ref n a0 b0 κ
  apply isProbabilityMeasure_iff.mpr
  simp [reference,smul_eq_mul,ENNReal.inv_mul_cancel (ref_univ_ne n a b) (measure_ne_top _ _)]

theorem coord_slice (n : ℕ) (c : ℝ) : volume {x : Space n | coord x=c}=0 := by
  let proj : Space n →ₗ[ℝ] ℝ := {toFun:=coord,map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
  let v : Space n := PiLp.single 2 0 c
  have vproj : proj v=c := by change (PiLp.single 2 (0 : Fin (n+1)) c : Space n).ofLp 0=c;simp
  have nproj : LinearMap.ker proj ≠ ⊤ := by
    intro h
    have hh : (PiLp.single 2 (0 : Fin (n+1)) (1:ℝ))∈LinearMap.ker proj := h ▸ Submodule.mem_top
    change (PiLp.single 2 (0 : Fin (n+1)) (1:ℝ) : Space n).ofLp 0=0 at hh;simp at hh
  have ss : {x : Space n | coord x=c}=(fun x => x + (-v)) ⁻¹' (LinearMap.ker proj : Set (Space n)) := by
    ext x;change proj x =c ↔ proj (x+ -v)=0;rw [map_add,map_neg,vproj];constructor <;> intro h <;> linarith
  rw [ss,measure_preimage_add_right,Measure.addHaar_submodule volume _ nproj]

theorem slice_ae (n : ℕ) (a b c : ℝ) :
    ∀ᵐ x ∂reference n a b,coord x ≠ c := by
  have h := (withDensity_absolutelyContinuous volume (fun x : Space n => (Real.toNNReal (refDensity a b x) : ℝ≥0∞))) (coord_slice n c)
  change refMeasure n a b {x | coord x=c}=0 at h
  apply ae_iff.mpr
  simpa [reference,not_not,Measure.smul_apply,smul_eq_mul] using (show (refMeasure n a b univ)⁻¹ * refMeasure n a b {x | coord x=c}=0 by rw [h];simp)

theorem halfspace_continuous {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {f : Space n→ℝ} (hi : Integrable f ν) :
    Continuous (fun c : ℝ => ∫ x, if c≤coord x then f x else 0 ∂ν) := by
  apply continuous_iff_continuousAt.mpr;intro c
  apply continuousAt_of_dominated
    (Filter.Eventually.of_forall fun t =>
      hi.aestronglyMeasurable.indicator (measurableSet_le (f:=fun _ => t) measurable_const (coord_meas n)))
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => show ‖ite (t≤coord x) (f x) 0‖≤‖f x‖ by split <;> simp)
    hi.norm
  filter_upwards [hν c] with x hx
  rcases lt_or_gt_of_ne hx with l|r
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds l] with t ht;simp [not_le.mpr ht]
  · apply (continuousAt_const (y:=f x)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds r] with t ht;simp [ht.le]

theorem reference_order_limit (n : ℕ) {a b γ s : ℝ} (a0 : 0<a) (b0 : 0<b) (g0 : 0<γ) (s0 : 0<s)
    (hs : s*γ < exponent n a b) (c : ℝ) :
    Tendsto (fun k => ∫ x,(tilt γ c k x)^s ∂reference n a b) atTop
      (𝓝 ((reference n a b).real {x | c≤coord x})) := by
  have h := integral_tilt_orders n a0 b0 g0 s0 hs c
  simpa [reference,integral_smul_measure,Measure.real,Measure.smul_apply,ENNReal.toReal_mul,smul_eq_mul] using
    h.const_mul ((refMeasure n a b univ)⁻¹).toReal

end PowerTail

namespace PowerTail
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

def moment {E : Type*} [MeasurableSpace E] (ν : Measure E) (h : E→ℝ) (s : ℝ) := ∫ x,(h x)^s ∂ν
def logMoment {E : Type*} [MeasurableSpace E] (ν : Measure E) (h : E→ℝ) := ∫ x,h x*Real.log (h x) ∂ν
def divergence {E : Type*} [MeasurableSpace E] (p : ℝ) (ν : Measure E) (u : E→ℝ) :=
  if p=1 then logMoment ν u else Real.log (moment ν u p)/(p-1)
def normalized {E : Type*} [MeasurableSpace E] (ν : Measure E) (h : E→ℝ) (x : E) := h x / moment ν h 1

theorem mul_log_bound {z s : ℝ} (h0 : 0≤z) (hs : 1<s) :
    |z*Real.log z| ≤ 1+z^s/(s-1) := by
  have sp : 0<s-1 := by linarith
  have zz := Real.rpow_nonneg h0 s
  by_cases zero : z=0
  · subst z;simp [Real.zero_rpow (by linarith : s≠0)]
  have zp : 0<z := lt_of_le_of_ne h0 (Ne.symm zero)
  have logb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos zp (s-1))
  rw [Real.log_rpow zp] at logb
  have prod : z*(z^(s-1))=z^s := by nth_rewrite 1 [←Real.rpow_one z];rw [←Real.rpow_add zp];congr 1;ring
  apply abs_le.mpr;constructor
  · have := Real.self_sub_one_le_mul_log h0
    have hd := div_nonneg zz sp.le
    linarith
  · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply (le_div_iff₀ sp).mpr
    nlinarith [mul_le_mul_of_nonneg_left logb h0]

theorem reference_poly (n : ℕ) {a b s : ℝ} (a0 : 0<a) (b0 : 0<b) (s0 : 0≤s) (hs : s<exponent n a b) :
    Integrable (fun x : Space n => (1+‖x‖)^s) (reference n a b) := by
  have κ := s0.trans_lt hs
  haveI := finite_ref n a0 b0 κ
  have hi := (ref_moment n a0 b0 s0).mpr hs
  have bound : Integrable (fun x : Space n => (2:ℝ)^s*(1+‖x‖^s)) (refMeasure n a b) :=
    ((integrable_const (1:ℝ)).add hi).const_mul _
  have ii : Integrable (fun x : Space n => (1+‖x‖)^s) (refMeasure n a b) := bound.mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity : 0≤1+‖x‖) _)] using one_add_bound (norm_nonneg x) s0)
  exact ii.smul_measure (by exact ENNReal.inv_ne_top.mpr (ref_univ_ne n a b))

theorem logarithmic_limit (n : ℕ) {a b γ : ℝ} (a0 : 0<a) (b0 : 0<b) (g0 : 0<γ) (h : γ<exponent n a b) (c : ℝ) :
    Tendsto (fun k => logMoment (reference n a b) (tilt γ c k)) atTop (𝓝 0) := by
  let s := (1+exponent n a b/γ)/2
  have hs : 1<s := by unfold s; have hh : 1<exponent n a b/γ := (one_lt_div g0).mpr h;linarith
  have sg : 0<s*γ := mul_pos (by linarith) g0
  have upper : s*γ < exponent n a b := by unfold s;field_simp;linarith
  let ν := reference n a b
  letI : IsProbabilityMeasure ν := reference_probability n a0 b0 (g0.trans h)
  let D := fun x : Space n => 1+(1+‖x‖)^(s*γ)/(s-1)
  have iD : Integrable D ν := (integrable_const _).add ((reference_poly n a0 b0 sg.le upper).div_const _)
  have hd : 0<s-1 := by linarith
  change Tendsto (fun k => ∫ x, tilt γ c k x*Real.log (tilt γ c k x) ∂ν) atTop (𝓝 0)
  rw [←integral_zero (α:=Space n) (μ:=ν) (G:=ℝ)]
  apply tendsto_integral_of_dominated_convergence D (fun k => ((tilt_meas n γ c k).mul (tilt_meas n γ c k).log).aestronglyMeasurable) iD
  · intro k;apply Filter.Eventually.of_forall;intro x
    rw [Real.norm_eq_abs]
    apply (mul_log_bound (tilt_nonneg ..) hs).trans
    unfold D
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hd.le
    have le := Real.rpow_le_rpow (tilt_nonneg ..) (tilt_bound g0.le c k x) (by linarith : 0≤s)
    simpa [←Real.rpow_mul (by positivity : 0≤1+‖x‖),mul_comm γ s] using le
  · apply Filter.Eventually.of_forall;intro x
    have hh := Real.continuous_mul_log.continuousAt.tendsto.comp (tilt_converges γ c x)
    by_cases hx : c≤coord x <;> simpa [Function.comp_def,hx] using hh

theorem relative_log_formula {E : Type*} [MeasurableSpace E] (ν : Measure E) (h : E→ℝ)
    (Z : 0<moment ν h 1) (ii : Integrable h ν) (il : Integrable (fun x => h x*Real.log (h x)) ν) :
    logMoment ν (normalized ν h)=logMoment ν h/moment ν h 1-Real.log (moment ν h 1) := by
  let z := moment ν h 1
  have zz : (∫ x,h x ∂ν)=z := by simp [z,moment]
  have point (x : E) : normalized ν h x*Real.log (normalized ν h x)=(h x*Real.log (h x)-Real.log z*h x)/z := by
    by_cases he : h x=0
    · simp [normalized,he]
    · unfold normalized;change h x/z*Real.log (h x/z)=_;rw [Real.log_div he Z.ne'];ring
  unfold logMoment; simp_rw [point];rw [integral_div,integral_sub il (ii.const_mul _),integral_const_mul,zz]
  change _/z=_/z-Real.log z
  have nz : z≠0 := Z.ne'
  field_simp [nz]

theorem relative_power_formula {E : Type*} [MeasurableSpace E] (ν : Measure E) (h : E→ℝ)
    (hn : ∀ x,0≤h x) (Z : 0<moment ν h 1) (p : ℝ) :
    moment ν (normalized ν h) p=moment ν h p/(moment ν h 1)^p := by
  unfold moment normalized; simp_rw [Real.div_rpow (hn _) Z.le];rw [integral_div];rfl

theorem tilt_stats {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν] {γ : ℝ} (g0 : 0≤γ) (c : ℝ) (k : ℕ) :
    Integrable (tilt γ c k) ν ∧ Integrable (fun x => tilt γ c k x * Real.log (tilt γ c k x)) ν ∧
      ∀ p : ℝ,0≤p → Integrable (fun x => (tilt γ c k x)^p) ν := by
  let B := Real.exp (γ*Real.log (radius k))
  have ht (x : Space n) : tilt γ c k x≤B := tilt_uniform n g0 c k x
  have hp (p : ℝ) (h : 0≤p) : Integrable (fun x : Space n => (tilt γ c k x)^p) ν := by
    apply Integrable.mono' (integrable_const (B^p)) ((tilt_meas ..).pow_const p).aestronglyMeasurable
    apply Filter.Eventually.of_forall;intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (tilt_nonneg ..) _)]
    exact Real.rpow_le_rpow (tilt_nonneg ..) (ht x) h
  have hi : Integrable (tilt γ c k) ν := by simpa using hp 1 zero_le_one
  refine ⟨hi,?_,hp⟩
  have il := (integrable_const (1:ℝ) (μ:=ν)).add ((hp 2 (by norm_num)).div_const (2-1))
  apply il.mono' ((tilt_meas ..).mul (tilt_meas ..).log).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => mul_log_bound (tilt_nonneg ..) (by norm_num : (1:ℝ)<2)

theorem divergence_limit (n : ℕ) {a b γ p : ℝ} (a0 : 0<a) (b0 : 0<b) (g0 : 0<γ) (p0 : 0<p)
    (h1 : γ<exponent n a b) (hp : p*γ<exponent n a b) (c : ℝ)
    (mpos : 0<(reference n a b).real {x | c≤coord x}) :
    Tendsto (fun k => divergence p (reference n a b) (normalized (reference n a b) (tilt γ c k)))
      atTop (𝓝 (-Real.log ((reference n a b).real {x | c≤coord x}))) := by
  let ν := reference n a b
  let m := ν.real {x | c≤coord x}
  have mp : 0<m := mpos
  letI : IsProbabilityMeasure ν := reference_probability n a0 b0 (g0.trans h1)
  have ll : Tendsto (fun k => moment ν (tilt γ c k) 1) atTop (𝓝 m) :=
    reference_order_limit n a0 b0 g0 one_pos (by simpa using h1) c
  have pp : Tendsto (fun k => moment ν (tilt γ c k) p) atTop (𝓝 m) := reference_order_limit n a0 b0 g0 p0 hp c
  have ev := ll.eventually (lt_mem_nhds mp)
  by_cases eq : p=1
  · subst p;have lo := logarithmic_limit n a0 b0 g0 h1 c
    have lim := (lo.div ll mp.ne').sub (ll.log mp.ne')
    apply (show Tendsto _ _ (𝓝 (-Real.log m)) from by simpa using lim).congr'
    filter_upwards [ev] with k hk
    simp only [divergence,if_pos rfl]
    exact (relative_log_formula ν _ hk (tilt_stats (ν:=ν) g0.le c k).1 (tilt_stats (ν:=ν) g0.le c k).2.1).symm
  · have lim := ((pp.div (ll.rpow_const (Or.inl mp.ne')) (Real.rpow_pos_of_pos mp p).ne').log (div_pos mp (Real.rpow_pos_of_pos mp p)).ne').div_const (p-1)
    have eqm : Real.log (m/m^p)/(p-1) = -Real.log m := by
      rw [Real.log_div mp.ne' (Real.rpow_pos_of_pos mp _).ne',Real.log_rpow mp]
      field_simp [sub_ne_zero.mpr eq];ring
    rw [eqm] at lim
    apply lim.congr';filter_upwards [ev] with k hk
    change Real.log (moment ν (tilt γ c k) p/(moment ν (tilt γ c k) 1)^p)/(p-1)=divergence p ν _
    rw [divergence,if_neg eq,relative_power_formula ν (tilt γ c k) (tilt_nonneg γ c k) hk]

end PowerTail

namespace PowerTail
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

def mass {n : ℕ} (ν : Measure (Space n)) (c : ℝ) := ν.real {x | c≤coord x}
theorem mass_eq_integral {n : ℕ} (ν : Measure (Space n)) (c : ℝ) :
    mass ν c = ∫ x,if c≤coord x then (1:ℝ) else 0 ∂ν := by
  let A := {x : Space n | c≤coord x}
  change ν.real A = ∫ x,A.indicator (fun _ => (1:ℝ)) x ∂ν
  rw [integral_indicator (measurableSet_le measurable_const (coord_meas _))];simp [A]

theorem mass_limits {n : ℕ} (ν : Measure (Space n)) [IsProbabilityMeasure ν] :
    Tendsto (fun j : ℕ => mass ν (-(j:ℝ))) atTop (𝓝 1) ∧ Tendsto (fun j : ℕ => mass ν j) atTop (𝓝 0) := by
  have meas (c : ℝ) : AEStronglyMeasurable (fun x : Space n => if c≤coord x then (1:ℝ) else 0) ν :=
    (Measurable.ite (measurableSet_le measurable_const (coord_meas _)) measurable_const measurable_const).aestronglyMeasurable
  have bound (c : ℝ) (x : Space n) : ‖ite (c≤coord x) (1:ℝ) 0‖ ≤ 1 := by split <;> norm_num
  simp_rw [mass_eq_integral];constructor
  · suffices H : Tendsto (fun j : ℕ => ∫ x,if -(j:ℝ)≤coord x then (1:ℝ) else 0 ∂ν) atTop (𝓝 (∫ _ : Space n,(1:ℝ) ∂ν)) by simpa using H
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => meas _) (integrable_const _) (fun j => .of_forall (bound _))
    apply Filter.Eventually.of_forall;intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-coord x))] with j hj
    rw [if_pos (by linarith)]
  · suffices H : Tendsto (fun j : ℕ => ∫ x,if (j:ℝ)≤coord x then (1:ℝ) else 0 ∂ν) atTop (𝓝 (∫ _ : Space n,(0:ℝ) ∂ν)) by simpa using H
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => meas _) (integrable_const _) (fun j => .of_forall (bound _))
    apply Filter.Eventually.of_forall;intro x;apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (coord x))] with j hj
    rw [if_neg (not_le.mpr hj)]

theorem bracket {n : ℕ} (ν : Measure (Space n)) [IsProbabilityMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {d : ℝ} (d0 : 0<d) :
    ∃ l r : ℝ, l≤r ∧ 0<mass ν l ∧ 0<mass ν r ∧ -Real.log (mass ν l)<d ∧ d< -Real.log (mass ν r) := by
  let m := Real.exp (-d)
  have mp : 0<m := Real.exp_pos _
  have m1 : m<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have tails := mass_limits ν
  obtain ⟨j,lj,rj⟩ := ((tails.1.eventually (lt_mem_nhds m1)).and (tails.2.eventually (gt_mem_nhds (show 0<m/2 by positivity)))).exists
  have con : Continuous (mass ν) := by
    simp_rw [funext (mass_eq_integral ν)]
    exact halfspace_continuous hν (integrable_const _)
  have lr : -(j:ℝ)≤j := by have := Nat.cast_nonneg (α:=ℝ) j;linarith
  obtain ⟨r,rb,hr⟩ := intermediate_value_Icc' lr con.continuousOn (show m/2∈Icc (mass ν j) (mass ν (-j)) from ⟨rj.le,by linarith⟩)
  refine ⟨-j,r,rb.1,mp.trans lj,hr ▸ (by positivity),?_,?_⟩
  · have := Real.log_lt_log mp lj;dsimp [m] at this;rw [Real.log_exp] at this;linarith
  · have less := Real.log_lt_log (show 0<m/2 by positivity) (show m/2<m by linarith)
    rw [hr];dsimp [m] at less;rw [Real.log_exp] at less;linarith

theorem nested {n : ℕ} (γ : ℝ) {l c : ℝ} (h : l≤c) (k : ℕ) (x : Space n) :
    tilt γ c k x = if c≤coord x then tilt γ l k x else 0 := by
  by_cases cx : c≤coord x
  · simp [tilt,cx,h.trans cx]
  · simp [tilt,cx]

theorem moment_antitone {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν] {γ s : ℝ}
    (g0 : 0≤γ) (s0 : 0<s) (k : ℕ) : Antitone (fun c => moment ν (tilt γ c k) s) := by
  intro c l h
  apply integral_mono ((tilt_stats g0 l k).2.2 s s0.le) ((tilt_stats g0 c k).2.2 s s0.le)
  intro x;change tilt γ l k x ^ s ≤ tilt γ c k x ^ s;rw [nested γ h];split
  · exact le_rfl
  · rw [Real.zero_rpow s0.ne'];exact Real.rpow_nonneg (tilt_nonneg ..) s

theorem cutoff_integrals {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {γ : ℝ} (g0 : 0≤γ) (k : ℕ) (l r : ℝ) :
    (∀ s : ℝ,0<s → ContinuousOn (fun c => moment ν (tilt γ c k) s) (Icc l r)) ∧
    ContinuousOn (fun c => logMoment ν (tilt γ c k)) (Icc l r) := by
  constructor
  · intro s hs;apply (halfspace_continuous hν ((tilt_stats g0 l k).2.2 s hs.le)).continuousOn.congr
    intro c hc;unfold moment;apply integral_congr_ae;filter_upwards with x;rw [nested γ hc.1];split <;> simp [Real.zero_rpow hs.ne']
  · apply (halfspace_continuous hν (tilt_stats g0 l k).2.1).continuousOn.congr
    intro c hc;unfold logMoment;apply integral_congr_ae;filter_upwards with x;rw [nested γ hc.1];split <;> simp

theorem cutoff_divergence {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {γ p : ℝ} (g0 : 0≤γ) (p0 : 0<p) (k : ℕ) (l r : ℝ)
    (zr : 0<moment ν (tilt γ r k) 1) (pr : 0<moment ν (tilt γ r k) p) :
    ContinuousOn (fun c => divergence p ν (normalized ν (tilt γ c k))) (Icc l r) := by
  have zz (c : ℝ) (h : c∈Icc l r) := zr.trans_le (moment_antitone g0 one_pos k h.2)
  have pp (c : ℝ) (h : c∈Icc l r) := pr.trans_le (moment_antitone g0 p0 k h.2)
  obtain ⟨cs,cl⟩ := cutoff_integrals hν g0 k l r
  have Z := cs 1 one_pos
  by_cases eq : p=1
  · subst p;apply ((cl.div Z (fun c h => (zz c h).ne')).sub (Z.log (fun c h => (zz c h).ne'))).congr
    intro c h;simp only [divergence,if_pos rfl]
    exact relative_log_formula ν _ (zz c h) (tilt_stats g0 c k).1 (tilt_stats g0 c k).2.1
  · have den := Z.rpow_const (p:=p) (fun c h => Or.inl (zz c h).ne')
    have lp := ((cs p p0).div den (fun c h => (Real.rpow_pos_of_pos (zz c h) p).ne')).log
      (fun c h => (div_pos (pp c h) (Real.rpow_pos_of_pos (zz c h) _)).ne')
    apply (lp.div_const (p-1)).congr
    intro c h;simp only [divergence,if_neg eq,relative_power_formula ν (tilt γ c k) (tilt_nonneg γ c k) (zz c h),Pi.div_apply]

end PowerTail

namespace PowerTail
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

def CompactLogAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E→ℝ) : Prop :=
  ∃ S : Set E, IsCompact S ∧ Convex ℝ S ∧ ∃ ℓ : E →L[ℝ] ℝ,∃ t : ℝ,
    u=S.indicator (fun x => Real.exp (ℓ x+t))

theorem tilt_log_affine {n : ℕ} (ν : Measure (Space n)) (γ c : ℝ) (k : ℕ) (z : 0<moment ν (tilt γ c k) 1) :
    CompactLogAffine (normalized ν (tilt γ c k)) := by
  let ℓ : Space n →L[ℝ] ℝ := PiLp.proj 2 _ (0 : Fin (n+1))
  let S := closedBall (0 : Space n) (radius k) ∩ {x | c≤ℓ x}
  refine ⟨S,(isCompact_closedBall ..).inter_right (isClosed_le continuous_const ℓ.continuous),
    (convex_closedBall ..).inter ((convex_Ici (𝕜:=ℝ) c).linear_preimage ℓ.toLinearMap),
    (γ*(Real.log (radius k)/radius k)) • ℓ,-Real.log (moment ν (tilt γ c k) 1),?_⟩
  ext x
  have mem : x∈S ↔ ‖x‖≤radius k ∧ c≤coord x := by simp [S,ℓ,coord,mem_closedBall]
  by_cases h : x∈S
  · rw [Set.indicator_of_mem h,Real.exp_add,Real.exp_neg,Real.exp_log z]
    simp only [normalized,tilt,if_pos (mem.mp h),ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv];rfl
  · simp [normalized,tilt,Set.indicator,h,not_iff_not.mpr mem |>.mp h]

theorem choice_exponents {κ p q : ℝ} (hκ : 0<κ) (hp : 0<p) (qp : p<q) (q1 : 1<q) :
    ∃ γ η : ℝ,0<γ ∧ γ<κ ∧ p*γ<κ ∧ 0<η ∧ η<1 ∧ 0<q*γ*η-κ := by
  let m := max 1 p
  have m0 : 0<m := lt_of_lt_of_le one_pos (le_max_left ..)
  have mq : m<q := max_lt q1 qp
  have q0 := m0.trans mq
  have h := div_lt_div_of_pos_left hκ m0 mq
  obtain ⟨γ,hγ,hg⟩ := exists_between h
  have g0 : 0<γ := (div_pos hκ q0).trans hγ
  have gm := (lt_div_iff₀ m0).mp hg
  have qg := (div_lt_iff₀ q0).mp hγ
  have gp : 0<q*γ := mul_pos q0 g0
  have eg : κ/(q*γ)<1 := (div_lt_one gp).mpr (by linarith)
  obtain ⟨η,he,e1⟩ := exists_between eg
  have end' := (div_lt_iff₀ gp).mp he
  have lm : 1≤m := le_max_left ..;have pm : p≤m := le_max_right ..
  exact ⟨γ,η,g0,by nlinarith [mul_le_mul_of_nonneg_left lm g0.le],
    by nlinarith [mul_le_mul_of_nonneg_left pm g0.le],(div_pos hκ gp).trans he,e1,by nlinarith⟩

theorem high_cap (n : ℕ) {a b γ q η : ℝ} (a0 : 0<a) (b0 : 0<b) (κ : 0<exponent n a b)
    (g0 : 0<γ) (q0 : 0<q) (e0 : 0<η) (e1 : η<1) (qe : 0<q*γ*η-exponent n a b) (r L : ℝ) :
    ∀ᶠ k : ℕ in atTop,∀ c≤r,L<moment (reference n a b) (tilt γ c k) q := by
  haveI := finite_ref n a0 b0 κ
  let K := (((refMeasure n a b) univ)⁻¹).toReal
  have K0 : 0<K := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr (ref_univ_ne n a b))
  let V := volume.real (ball (0 : Space n) 1)
  have V0 : 0<V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let B := (((1-η)/2)^(n+1)*V)*(2:ℝ)^(-a)
  have B0 : 0<B := by unfold B;positivity
  have rr : Tendsto radius atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have eR := (tendsto_const_mul_atTop_of_pos e0).mpr rr
  have high := (tendsto_const_mul_atTop_of_pos (mul_pos K0 B0)).mpr ((tendsto_rpow_atTop qe).comp rr)
  filter_upwards [eR.eventually (eventually_ge_atTop r),high.eventually (eventually_gt_atTop L)] with k k1 k2
  intro c hc
  have bound := upper_order_lower_bound n a0 b0 κ g0 q0 e0 e1 k (hc.trans k1)
  unfold moment reference;rw [integral_smul_measure,smul_eq_mul]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left bound K0.le)
  change L<K*(B*(radius k)^_)
  change L<(K*B)*(radius k)^_ at k2
  linarith

/-- Fixing the exact lower Rényi divergence gives no finite upper bound at the higher order. -/
theorem fixed_order_obstruction (n : ℕ) {a b p q : ℝ} (b0 : 0<b) (κ : 0<exponent n a b)
    (p0 : 0<p) (pq : p<q) (q1 : 1<q) {d : ℝ} (d0 : 0<d) (L : ℝ) :
    IsProbabilityMeasure (reference n a b) ∧ ∃ u : Space n→ℝ,Measurable u ∧ (∀ x,0≤u x) ∧
      Integrable u (reference n a b) ∧ (∫ x,u x ∂reference n a b)=1 ∧ CompactLogAffine u ∧
      divergence p (reference n a b) u=d ∧ L<divergence q (reference n a b) u := by
  have a0 : 0<a := by unfold exponent at κ;by_contra! h;have := mul_nonpos_of_nonpos_of_nonneg h b0.le;have := Nat.cast_nonneg (α:=ℝ) n;linarith
  let ν := reference n a b
  letI : IsProbabilityMeasure ν := reference_probability n a0 b0 κ
  refine ⟨inferInstance,?_⟩
  obtain ⟨γ,η,g0,g1,gp,e0,e1,qe⟩ := choice_exponents κ p0 pq q1
  have q0 := p0.trans pq
  obtain ⟨l,r,lr,lz,rz,ld,rd⟩ := bracket ν (slice_ae n a b) d0
  have dl := divergence_limit n a0 b0 g0 p0 g1 gp l lz
  have dr := divergence_limit n a0 b0 g0 p0 g1 gp r rz
  have Zr := reference_order_limit n a0 b0 g0 one_pos (by simpa using g1) r
  have Zl := reference_order_limit n a0 b0 g0 one_pos (by simpa using g1) l
  have pr := reference_order_limit n a0 b0 g0 p0 gp r
  have m2 : mass ν l < 2 := by
    have h := measureReal_mono (μ:=ν) (s₁:={x | l≤coord x}) (s₂:=univ) (subset_univ _)
    rw [probReal_univ] at h;exact h.trans_lt (by norm_num)
  let T := (2:ℝ)^q * Real.exp ((q-1)*L)
  obtain ⟨k,dk⟩ := ((dl.eventually (gt_mem_nhds ld)).and ((dr.eventually (lt_mem_nhds rd)).and
    ((Zr.eventually (lt_mem_nhds rz)).and ((Zl.eventually (gt_mem_nhds m2)).and
    ((pr.eventually (lt_mem_nhds rz)).and (high_cap n a0 b0 κ g0 q0 e0 e1 qe r T)))))).exists
  obtain ⟨dlk,drk,zrk,zlk,prk,qk⟩ := dk
  have cf := cutoff_divergence (ν:=ν) (slice_ae n a b) g0.le p0 k l r zrk prk
  obtain ⟨c,hc,eq⟩ := intermediate_value_Icc lr cf (show d∈_ from ⟨dlk.le,drk.le⟩)
  let h : Space n→ℝ := tilt γ c k
  let z := moment ν h 1
  have z0 : 0<z := zrk.trans_le (moment_antitone g0.le one_pos k hc.2)
  have z2 : z≤2 := ((moment_antitone g0.le one_pos k hc.1)).trans zlk.le
  have hm := (tilt_stats (ν:=ν) g0.le c k).1
  refine ⟨normalized ν h,(tilt_meas n γ c k).div_const _,fun x => div_nonneg (tilt_nonneg ..) z0.le,
    hm.div_const _,?_,tilt_log_affine ν _ _ _ z0,eq,?_⟩
  · unfold normalized;rw [integral_div];change (∫ x,h x ∂ν)/z=1
    have eqz : (∫ x,h x ∂ν)=z := by simp [z,moment]
    rw [eqz,div_self z0.ne']
  · rw [divergence,if_neg (ne_of_gt q1),relative_power_formula ν h (tilt_nonneg γ c k) z0]
    apply (lt_div_iff₀ (sub_pos.mpr q1)).mpr
    have B0 := Real.rpow_pos_of_pos z0 q
    have high' := qk c hc.2
    have T0 : 0<T := mul_pos (Real.rpow_pos_of_pos (by norm_num) q) (Real.exp_pos _)
    apply (Real.lt_log_iff_exp_lt (div_pos (T0.trans high') B0)).mpr
    apply (lt_div_iff₀ B0).mpr
    apply lt_of_le_of_lt _ high'
    change _ ≤ (2:ℝ)^q*Real.exp ((q-1)*L)
    rw [mul_comm L (q-1),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow z0.le z2 q0.le) (Real.exp_pos _).le

end PowerTail

namespace PowerTail
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

def relativeLaw {E : Type*} [MeasurableSpace E] (ν : Measure E) (v : E→ℝ) :=
  ν.withDensity fun x => ENNReal.ofReal (v x)

theorem large_curvature {F : ℝ→ℝ} (an : ∀ t,AnalyticAt ℝ F t) {B : ℝ} (b0 : 0≤B)
    (big : B<F 2 - F 1 - deriv F 1) : ∃ t∈Ioo (1:ℝ) 2,B < iteratedDeriv 2 F t := by
  have d1 : Differentiable ℝ F := fun t => (an t).differentiableAt
  have d2 : Differentiable ℝ (deriv F) := fun t => (an t).deriv.differentiableAt
  obtain ⟨s,h,hs⟩ := exists_deriv_eq_slope F (by norm_num : (1:ℝ)<2) d1.continuous.continuousOn d1.differentiableOn
  obtain ⟨t,h',ht⟩ := exists_deriv_eq_slope (deriv F) h.1 d2.continuous.continuousOn d2.differentiableOn
  refine ⟨t,⟨h'.1,h'.2.trans h.2⟩,?_⟩
  rw [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,ht]
  apply (lt_div_iff₀ (sub_pos.mpr h.1)).mpr
  norm_num at hs
  nlinarith [mul_nonneg b0 (sub_nonneg.mpr h.2.le)]

theorem varentropy_from_gap {n : ℕ} (ν : Measure (Space n)) [IsProbabilityMeasure ν]
    {u : Space n→ℝ} (hu : CompactLogAffine u) (normed : (∫ x,u x ∂ν)=1)
    {B : ℝ} (b0 : 0≤B) (gap : B<divergence 2 ν u-divergence 1 ν u) :
    ∃ v : Space n→ℝ,Measurable v ∧ (∀ x,0≤v x) ∧ (∫ x,v x ∂ν)=1 ∧ CompactLogAffine v ∧
      IsProbabilityMeasure (relativeLaw ν v) ∧ B<variance (fun x => Real.log (v x)) (relativeLaw ν v) := by
  obtain ⟨S,compact,cv,ℓ,b,eq⟩ := hu
  let μ := ν.restrict S
  let X := fun x : Space n => ℓ x+b
  have con : Continuous X := ℓ.continuous.add continuous_const
  have sm := compact.measurableSet
  have inte (t : ℝ) : Integrable (fun x => Real.exp (t*X x)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul con)).continuousOn.integrableOn_compact compact
  have inside (t : ℝ) : t∈interior (integrableExpSet X μ) := by
    have hh : integrableExpSet X μ=univ := eq_univ_of_forall inte
    rw [hh,interior_univ];exact mem_univ _
  have mu1 : mgf X μ 1=1 := by
    rw [eq,integral_indicator sm] at normed
    simpa [mgf,μ,X] using normed
  have muNe : μ≠0 := by intro hh;simp [hh,mgf] at mu1
  letI : NeZero μ := ⟨muNe⟩
  have poweq (t : ℝ) (t0 : 0<t) : moment ν u t=mgf X μ t := by
    rw [moment,eq];unfold mgf
    change _=∫ x in S,Real.exp (t*X x) ∂ν
    rw [←integral_indicator sm];congr 1;ext x
    by_cases hx : x∈S <;> simp [Set.indicator,hx,X,Real.zero_rpow t0.ne',←Real.exp_mul,mul_comm t]
  have lmeq : logMoment ν u=deriv (cgf X μ) 1 := by
    rw [deriv_cgf (inside 1),mu1,div_one,logMoment,eq]
    change _=∫ x in S,X x*Real.exp (1*X x) ∂ν
    rw [←integral_indicator sm];congr 1;ext x
    by_cases hx : x∈S <;> simp [Set.indicator,hx,X,mul_comm]
  have main : B<cgf X μ 2 - cgf X μ 1 - deriv (cgf X μ) 1 := by
    simpa [show (2:ℝ)-1=1 by norm_num,divergence,show (2:ℝ)≠1 by norm_num,poweq 2 (by norm_num),cgf,mu1,lmeq] using gap
  obtain ⟨t,h,lo⟩ := large_curvature (fun t => analyticAt_cgf (inside t)) b0 main
  let Z := mgf X μ t
  have zp : 0<Z := mgf_pos' muNe (inte t)
  let v := S.indicator (fun x => Real.exp (t*X x)/Z)
  have veq : relativeLaw ν v=μ.tilted (fun x => t*X x) := by
    rw [relativeLaw,Measure.tilted]
    have I : (fun x => ENNReal.ofReal (v x))=S.indicator (fun x => ENNReal.ofReal (Real.exp (t*X x)/Z)) := by
      ext x;by_cases hx : x∈S <;> simp [v,Set.indicator,hx]
    rw [I,withDensity_indicator sm];rfl
  have prob : IsProbabilityMeasure (relativeLaw ν v) := by rw [veq];exact isProbabilityMeasure_tilted (inte t)
  haveI : IsProbabilityMeasure (μ.tilted (fun x => t*X x)) := isProbabilityMeasure_tilted (inte t)
  have als : ∀ᵐ x ∂μ.tilted (fun x => t*X x),x∈S :=
    tilted_absolutelyContinuous _ _ (show ∀ᵐ x ∂μ,x∈S from ae_restrict_mem sm)
  have logs : (fun x => Real.log (v x)) =ᵐ[μ.tilted (fun x => t*X x)] fun x => t*X x - Real.log Z := by
    filter_upwards [als] with x hx;simp [v,Set.indicator,hx,Real.log_div (Real.exp_pos _).ne' zp.ne']
  refine ⟨v,((Real.measurable_exp.comp (measurable_const.mul con.measurable)).div_const _).indicator sm,?_,?_,?_,prob,?_⟩
  · intro x;by_cases hx : x∈S <;> simp [v,Set.indicator,hx,(div_pos (Real.exp_pos _) zp).le]
  · rw [show v=S.indicator (fun x => Real.exp (t*X x)/Z) by rfl,integral_indicator sm,integral_div]
    exact div_self zp.ne'
  · refine ⟨S,compact,cv,t • ℓ,t*b-Real.log Z,?_⟩
    apply congrArg S.indicator;ext x
    change Real.exp (t*(ℓ x+b))/Z = Real.exp (t*ℓ x+(t*b-Real.log Z))
    rw [show t*ℓ x+(t*b-Real.log Z)=t*(ℓ x+b)-Real.log Z by ring,Real.exp_sub,Real.exp_log zp]
  · rw [veq,variance_congr logs,variance_sub_const (by exact (measurable_const.mul con.measurable).aestronglyMeasurable),
      variance_const_mul,variance_tilted_mul (inside t)]
    nlinarith [mul_nonneg (show 0≤t^2-1 by nlinarith [mul_nonneg (sub_nonneg.mpr h.1.le) (add_nonneg (by linarith [h.1] : 0≤t) zero_le_one)]) ((b0.trans lo.le))]

theorem unbounded_relative_varentropy (n : ℕ) {a b : ℝ} (b0 : 0<b) (κ : 0<exponent n a b) (L : ℝ) :
    ∃ v : Space n→ℝ,Measurable v ∧ (∀ x,0≤v x) ∧ (∫ x,v x ∂reference n a b)=1 ∧ CompactLogAffine v ∧
      IsProbabilityMeasure (relativeLaw (reference n a b) v) ∧
      L<variance (fun x => Real.log (v x)) (relativeLaw (reference n a b) v) := by
  let B := max 0 L
  obtain ⟨inst,u,_,_,_,norm,ha,exactD,high⟩ := fixed_order_obstruction n b0 κ (p:=1) (q:=2) one_pos (by norm_num) (by norm_num) (d:=1) one_pos (B+1)
  letI := inst
  obtain ⟨v,m,p,h,aff,P,vb⟩ := varentropy_from_gap (reference n a b) ha norm (le_max_left ..) (by rw [exactD];linarith)
  exact ⟨v,m,p,h,aff,P,(le_max_right (0:ℝ) L).trans_lt vb⟩

end PowerTail
