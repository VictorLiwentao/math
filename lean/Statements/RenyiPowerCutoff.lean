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
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section

namespace PowerTail
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped Topology ENNReal NNReal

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

def coord {n : ℕ} (x : Space n) := x.ofLp 0

theorem coord_meas (n : ℕ) : Measurable (@coord n) := by
  exact ((PiLp.continuous_apply 2 _ (0 : Fin (n+1)))).measurable

theorem coord_le {n : ℕ} (x : Space n) : coord x≤‖x‖ := by
  exact (le_abs_self _).trans (PiLp.norm_apply_le x (0 : Fin (n+1)))

def radius (k : ℕ) : ℝ := k+1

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

theorem density_integral (n : ℕ) (a b : ℝ) (f : Space n→ℝ) :
    (∫ x,f x ∂refMeasure n a b) = ∫ x,refDensity a b x*f x := by
  rw [refMeasure,integral_withDensity_eq_integral_smul (ref_meas n a b).real_toNNReal]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (ref_nonneg ..),smul_eq_mul]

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

/-- Finite lower divergence at a prescribed value, including the relative Shannon endpoint. -/
structure Prescribed {E : Type*} [MeasurableSpace E] (ν : Measure E) (p d : ℝ) (u : E→ℝ) : Prop where
  measurable : Measurable u
  nonnegative : ∀x,0≤u x
  integrable : Integrable u ν
  normalized : (∫x,u x ∂ν)=1
  power_integrable : p≠1 → Integrable (fun x=>(u x)^p) ν
  entropy_integrable : p=1 → Integrable (fun x=>u x*log (u x)) ν
  prescribed : divergence p ν u=d

def posSet {E : Type*} (u : E→ℝ) := {x | 0<u x}

theorem support_mass {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {p d : ℝ} (hp : 0<p) {u : E→ℝ} (H : Prescribed ν p d u) :
    exp (-d)≤ν.real (posSet u) := by
  let A:=posSet u
  let m:=ν.real A
  have out {x : E} (hx : x∉A) : u x=0:=le_antisymm (not_lt.mp hx) (H.nonnegative x)
  have restrict (F : ℝ→ℝ) (z : F 0=0) : (∫x in A,F (u x) ∂ν)=∫x,F (u x) ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [out hx,z])
  have total : (∫x in A,u x ∂ν)=1 := (restrict id rfl).trans H.normalized
  have pos : ν A≠0 := by
    intro h;rw [Measure.restrict_eq_zero.mpr h] at total;simp at total
  have mp : 0<m := ENNReal.toReal_pos pos (measure_ne_top _ _)
  have ae : ∀ᵐ x ∂ν.restrict A,u x∈Ici (0:ℝ):=Filter.Eventually.of_forall H.nonnegative
  have av : (⨍x in A,u x ∂ν)=m⁻¹ := by rw [setAverage_eq,total];simp [m]
  suffices hd : -log m≤d by
    change exp (-d)≤m
    exact (Real.exp_le_exp.mpr (by linarith : -d≤log m)).trans_eq (Real.exp_log mp)
  by_cases eq:p=1
  · have j:=Real.convexOn_mul_log.map_set_average_le continuous_mul_log.continuousOn isClosed_Ici
      pos (measure_ne_top _ _) ae H.integrable.integrableOn (H.entropy_integrable eq).integrableOn
    rw [av,setAverage_eq,restrict (fun t=>t*log t) (by simp)] at j
    have hd : logMoment ν u=d := by simpa [divergence,eq] using H.prescribed
    change m⁻¹*log m⁻¹≤m⁻¹*logMoment ν u at j
    rw [Real.log_inv,hd] at j;exact le_of_mul_le_mul_left j (inv_pos.mpr mp)
  · let M:=moment ν u p
    have pi:=H.power_integrable eq
    have peq:=restrict (fun t=>t^p) (Real.zero_rpow hp.ne')
    have am : (⨍x in A,(u x)^p ∂ν)=m⁻¹*M := by rw [setAverage_eq,peq];rfl
    have Mpos : 0<M := by
      apply (integral_pos_iff_support_of_nonneg (fun x=>Real.rpow_nonneg (H.nonnegative x) p) pi).mpr
      apply pos_iff_ne_zero.mpr
      convert pos using 2
      ext x
      simp only [Function.mem_support,posSet,A,mem_setOf_eq]
      exact ⟨fun e=>lt_of_le_of_ne (H.nonnegative x) (fun z=>e (by rw [←z,Real.zero_rpow hp.ne'])),
        fun e=>(Real.rpow_pos_of_pos e p).ne'⟩
    have hd : log M=d*(p-1) := by
      have f:=H.prescribed;rw [divergence,if_neg eq] at f
      exact (div_eq_iff (sub_ne_zero.mpr eq)).mp f
    have leftlog : log ((m⁻¹)^p)= -log m*p := by rw [Real.log_rpow (inv_pos.mpr mp),Real.log_inv];ring
    have rightlog : log (m⁻¹*M)= -log m+d*(p-1) := by rw [Real.log_mul (inv_ne_zero mp.ne') Mpos.ne',Real.log_inv,hd]
    rcases lt_or_gt_of_ne eq with low|high
    · have j:=(Real.concaveOn_rpow hp.le low.le).le_map_set_average (Real.continuous_rpow_const hp.le).continuousOn
        isClosed_Ici pos (measure_ne_top _ _) ae H.integrable.integrableOn pi.integrableOn
      rw [av,am] at j
      have l:=Real.log_le_log (mul_pos (inv_pos.mpr mp) Mpos) j
      rw [leftlog,rightlog] at l
      nlinarith [mul_pos_of_neg_of_neg (show p-1<0 by linarith) (show p-1<0 by linarith)]
    · have j:=(convexOn_rpow high.le).map_set_average_le (Real.continuous_rpow_const hp.le).continuousOn
        isClosed_Ici pos (measure_ne_top _ _) ae H.integrable.integrableOn pi.integrableOn
      rw [av,am] at j
      have l:=Real.log_le_log (Real.rpow_pos_of_pos (inv_pos.mpr mp) p) j
      rw [leftlog,rightlog] at l
      by_contra! neg;nlinarith [mul_pos (sub_pos.mpr high) (sub_pos.mpr neg)]

def refFactor (n : ℕ) (a b : ℝ) := ((refMeasure n a b univ)⁻¹).toReal

theorem refFactor_pos (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b) :
    0<refFactor n a b := by
  haveI:=finite_ref n ha hb hk
  unfold refFactor
  rw [ENNReal.toReal_inv];exact inv_pos.mpr (ENNReal.toReal_pos (ref_univ_ne n a b) (measure_ne_top _ _))

theorem measure_reference_formula {n : ℕ} (a b : ℝ) {A : Set (Space n)} (mA : MeasurableSet A) :
    (reference n a b).real A = refFactor n a b * ∫x in A,refDensity a b x := by
  rw [←integral_indicator_one mA,reference,integral_smul_measure,density_integral,smul_eq_mul]
  congr 1;rw [←integral_indicator mA];apply integral_congr_ae;filter_upwards with x
  by_cases h:x∈A <;> simp [h]

theorem density_sandwich {n : ℕ} {a b B : ℝ} (ha : 0<a) (hb : 0<b) {x : Space n} (h : ‖x‖≤B) :
    profile a b B≤refDensity a b x ∧ refDensity a b x≤1 := by
  unfold refDensity profile
  have hn:=Real.rpow_nonneg (norm_nonneg x) b
  exact ⟨Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr ha.le),
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr ha.le)⟩

theorem measure_reference_bounds {n : ℕ} {a b B : ℝ} (ha : 0<a) (hb : 0<b)
    {A : Set (Space n)} (mA : MeasurableSet A) (bd : ∀x∈A,‖x‖≤B) :
    refFactor n a b * (profile a b B * volume.real A) ≤ (reference n a b).real A ∧
    (reference n a b).real A ≤ refFactor n a b * volume.real A := by
  have incl : A⊆closedBall 0 B:=fun x hx=>by simpa using bd x hx
  have fin : volume A≠⊤:=(lt_of_le_of_lt (measure_mono incl) (measure_closedBall_lt_top)).ne
  have ic (t : ℝ):IntegrableOn (fun _ : Space n=>t) A volume:=integrableOn_const fin
  have iD : IntegrableOn (refDensity a b) A volume :=
    (ic 1).mono' (ref_meas n a b).aestronglyMeasurable (by filter_upwards [ae_restrict_mem mA] with x hx;simpa [Real.norm_eq_abs,abs_of_nonneg (ref_nonneg ..)] using (density_sandwich ha hb (bd x hx)).2)
  rw [measure_reference_formula _ _ mA]
  have k0 : 0≤refFactor n a b:=ENNReal.toReal_nonneg
  constructor
  · apply mul_le_mul_of_nonneg_left _ k0
    simpa [mul_comm] using setIntegral_mono_on (ic (profile a b B)) iD mA (fun x hx=>(density_sandwich ha hb (bd x hx)).1)
  · apply mul_le_mul_of_nonneg_left _ k0
    simpa using setIntegral_mono_on iD (ic 1) mA (fun x hx=>(density_sandwich ha hb (bd x hx)).2)

theorem small_complement {n : ℕ} (ν : Measure (Space n)) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0<B ∧ ν.real (closedBall 0 B)ᶜ<δ := by
  let A (j : ℕ):=(closedBall (0 : Space n) (radius j))ᶜ
  have mA (j) : MeasurableSet (A j):=measurableSet_closedBall.compl
  have lim : Tendsto (fun j=>∫x,(A j).indicator (fun _=>(1:ℝ)) x ∂ν) atTop (𝓝 (∫_ : Space n,(0:ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1) (fun j=>(measurable_const.indicator (mA j)).aestronglyMeasurable) (integrable_const _)
    · intro j;filter_upwards with x;by_cases h:x∈A j <;> simp [h]
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with j hj
      have bd : ‖x‖≤radius j := by unfold radius;linarith
      simp [A,mem_closedBall_zero_iff,bd]
  simp only [integral_indicator_const _ (mA _),smul_eq_mul,mul_one,integral_zero] at lim
  obtain ⟨j,hj⟩:=(lim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨radius j,by unfold radius;positivity,hj⟩

def PowerConcave {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : ℝ) (u : E→ℝ) :=
  ConcaveOn ℝ (posSet u) (fun x=>(u x)^s)

theorem homothety_image_meas {n : ℕ} {A : Set (Space n)} (h : MeasurableSet A)
    (x : Space n) {t : ℝ} (ht : t≠0) : MeasurableSet (AffineMap.homothety x t '' A) := by
  let e:=AffineEquiv.homothetyUnitsMulHom x (Units.mk0 t ht)
  change MeasurableSet (e.toEquiv '' A)
  rw [e.image_eq_preimage_symm]
  exact h.preimage (AffineMap.homothety_continuous x t⁻¹).measurable

theorem homothety_mix {n : ℕ} (x y : Space n) (t : ℝ) :
    AffineMap.homothety x t y=t • y+(1-t) • x := by
  rw [AffineMap.homothety_apply];change t • (y-x)+x=_
  module

theorem support_ball {n : ℕ} {ν : Measure (Space n)} [IsProbabilityMeasure ν] {p d B : ℝ}
    (hp : 0<p) {u : Space n→ℝ} (H : Prescribed ν p d u)
    (outside : ν.real (closedBall 0 B)ᶜ<exp (-d)/2) :
    exp (-d)/2≤ν.real (posSet u ∩ closedBall 0 B) := by
  have mass:=support_mass hp H
  have decomp:=measureReal_inter_add_sdiff (μ:=ν) (s:=posSet u) (t:=closedBall 0 B) measurableSet_closedBall
  have le:=measureReal_mono (μ:=ν) (show posSet u \ closedBall 0 B ⊆ (closedBall 0 B)ᶜ from fun _ h=>h.2)
  linarith

theorem polynomial_growth {n : ℕ} {a b p d s : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (hp : 0<p) (hs : 0<s) : ∃C : ℝ,0<C ∧ ∀u : Space n→ℝ, Prescribed (reference n a b) p d u →
      PowerConcave s u → ∀x,u x≤C*(2+‖x‖)^(1/s) := by
  let ν:=reference n a b
  letI : IsProbabilityMeasure ν:=reference_probability n ha hb hk
  let δ:=exp (-d)/2
  have pd : 0<δ:=by dsimp [δ];positivity
  obtain ⟨B,bp,outside⟩:=small_complement ν pd
  let ρ:=profile a b (B+1)
  have pr : 0<ρ:=by unfold ρ profile;positivity
  let m:=ρ*(1/2:ℝ)^(n+1)*δ
  have pm : 0<m:=by dsimp [m];positivity
  refine ⟨m⁻¹,inv_pos.mpr pm,?_⟩
  intro u H F x
  by_cases hx:0<u x
  case neg=>exact (not_lt.mp hx).trans (by positivity)
  let A:=posSet u ∩ closedBall 0 B
  have ma : MeasurableSet A:=(measurableSet_lt measurable_const H.measurable).inter measurableSet_closedBall
  have ba (y) (hy:y∈A) : ‖y‖≤B:=by simpa using hy.2
  let w:=(2+‖x‖)⁻¹
  let t:=1-w
  have den : 0<2+‖x‖:=by positivity
  have pw : 0<w:=inv_pos.mpr den
  have half : w≤1/2:=by unfold w;rw [←one_div];gcongr <;> linarith [norm_nonneg x]
  have pt : 0<t:=by dsimp [t];linarith
  have half' : (1/2:ℝ)≤t:=by dsimp [t];linarith
  have tw : t+w=1:=by dsimp [t];ring
  let J:=AffineMap.homothety x t '' A
  have mj : MeasurableSet J:=homothety_image_meas ma x pt.ne'
  have bj (z) (hz:z∈J) : ‖z‖≤B+1 := by
    obtain ⟨y,hy,rfl⟩:=hz
    rw [homothety_mix,show 1-t=w by dsimp [t];ring]
    have b1:=mul_le_mul_of_nonneg_left (ba y hy) pt.le
    have b2 : w*‖x‖≤1 := by change (2+‖x‖)⁻¹*‖x‖≤1;rw [←div_eq_inv_mul,div_le_one den];linarith
    apply (norm_add_le ..).trans;rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pw,abs_of_pos pt]
    nlinarith [mul_nonneg pw.le bp.le]
  have volumeJ : volume.real J=t^(n+1)*volume.real A := by
    simp [J,Measure.real,Measure.addHaar_image_homothety,finrank_euclideanSpace_fin,ENNReal.toReal_mul,abs_of_nonneg (pow_nonneg pt.le _)] <;> exact Or.inl (pow_nonneg pt.le _)
  have massA : δ≤refFactor n a b*volume.real A :=
    (support_ball (ν:=ν) hp H outside).trans (measure_reference_bounds ha hb ma ba).2
  have massJ : m≤ν.real J := by
    apply le_trans _ (measure_reference_bounds ha hb mj bj).1
    rw [volumeJ];change ρ*(1/2:ℝ)^(n+1)*δ≤refFactor n a b*(ρ*(t^(n+1)*volume.real A))
    calc _≤ρ*t^(n+1)*(refFactor n a b*volume.real A) := by gcongr
         _=_ := by ring
  let v:=w^(1/s)*u x
  have pv : 0≤v:=mul_nonneg (Real.rpow_nonneg pw.le _) hx.le
  have low (z) (hz:z∈J) : v≤u z := by
    obtain ⟨y,hy,rfl⟩:=hz
    rw [homothety_mix,show 1-t=w by dsimp [t];ring]
    have h:=F.2 hy.1 hx pt.le pw.le tw
    simp only [smul_eq_mul] at h
    have e:=le_trans (le_add_of_nonneg_left (mul_nonneg pt.le (Real.rpow_nonneg (H.nonnegative y) s))) h
    have h':=Real.rpow_le_rpow (mul_nonneg pw.le (Real.rpow_nonneg hx.le _)) e (one_div_nonneg.mpr hs.le)
    simpa [v,Real.mul_rpow pw.le (Real.rpow_nonneg hx.le s),←Real.rpow_mul hx.le,←Real.rpow_mul (H.nonnegative _) ,hs.ne'] using h'
  have normed : ν.real J*v≤1 := by
    rw [←H.normalized]
    apply le_trans _ (setIntegral_le_integral (s:=J) H.integrable (Filter.Eventually.of_forall H.nonnegative))
    simpa using setIntegral_mono_on (integrableOn_const (measure_ne_top ν J)) H.integrable.integrableOn mj low
  have product: m*v≤1:=(mul_le_mul_of_nonneg_right massJ pv).trans normed
  have uw : v≤m⁻¹ := by rw [←one_div,le_div_iff₀ pm,mul_comm];exact product
  have eq : v*(2+‖x‖)^(1/s)=u x := by
    dsimp [v,w];rw [Real.inv_rpow den.le];field_simp
  rw [←eq];exact mul_le_mul_of_nonneg_right uw (Real.rpow_nonneg den.le _)

def powerBase {n : ℕ} (l g ε : ℝ) (x : Space n) := (1+ε*max (coord x-l) 0)^g
def powerCap {n : ℕ} (c R : ℝ) := {x : Space n | ‖x‖≤R ∧ c≤coord x}
def powerTilt {n : ℕ} (l g ε c R : ℝ) (x : Space n) := (powerCap c R).indicator (powerBase l g ε) x

theorem base_meas (n : ℕ) (l g ε : ℝ) : Measurable (@powerBase n l g ε):=
  (measurable_const.add (measurable_const.mul (((coord_meas n).sub measurable_const).max measurable_const))).pow_const _
theorem cap_meas (n : ℕ) (c R : ℝ) : MeasurableSet (@powerCap n c R):=
  (measurableSet_le measurable_norm measurable_const).inter (measurableSet_le measurable_const (coord_meas n))
theorem powerTilt_meas (n : ℕ) (l g ε c R : ℝ) : Measurable (@powerTilt n l g ε c R):=
  (base_meas ..).indicator (cap_meas ..)
theorem base_pos {n : ℕ} (l g : ℝ) {ε : ℝ} (ep : 0≤ε) (x : Space n) : 0<powerBase l g ε x:=by
  unfold powerBase;positivity
theorem powerTilt_nn {n : ℕ} (l g : ℝ) {ε : ℝ} (ep : 0≤ε) (c R : ℝ) (x : Space n) :
    0≤powerTilt l g ε c R x := indicator_nonneg (fun _ _=>(base_pos _ _ ep _).le) x

theorem powerTilt_pow {n : ℕ} (l g ε c R : ℝ) {t : ℝ} (hp : 0<t) (x : Space n) :
    (powerTilt l g ε c R x)^t=(powerCap c R).indicator (fun y=>(powerBase l g ε y)^t) x := by
  by_cases h:x∈powerCap c R <;> simp [powerTilt,h,zero_rpow hp.ne']

theorem base_bound {n : ℕ} (l : ℝ) {g ε : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (x : Space n) :
    powerBase l g ε x≤((1+|l|)*(1+‖x‖))^g := by
  apply Real.rpow_le_rpow (by positivity) _ hg
  have h:=coord_le x
  have b : max (coord x-l) 0≤‖x‖+|l|:=max_le (by linarith [neg_abs_le l]) (by positivity)
  have z:=mul_le_mul_of_nonneg_right e1 (le_max_right (coord x-l) 0)
  nlinarith [mul_nonneg (abs_nonneg l) (norm_nonneg x)]

theorem cap_bound {n : ℕ} (l c R : ℝ) {g ε : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (x : Space n) :
    powerTilt l g ε c R x≤((1+|l|)*(1+max R 0))^g := by
  by_cases h:x∈powerCap c R
  · rw [powerTilt,indicator_of_mem h]
    apply (base_bound l hg ep e1 x).trans;apply Real.rpow_le_rpow (by positivity) _ hg
    exact mul_le_mul_of_nonneg_left (by linarith [h.1,le_max_left R 0]) (by positivity)
  · simp [powerTilt,h,Real.rpow_nonneg (show 0≤(1+|l|)*(1+max R 0) by positivity)]

theorem powerTilt_stats {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (l c R : ℝ) {g ε : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) :
    Integrable (powerTilt l g ε c R) ν ∧ Integrable (fun x=>powerTilt l g ε c R x*log (powerTilt l g ε c R x)) ν ∧
      ∀p : ℝ,0≤p → Integrable (fun x=>(powerTilt l g ε c R x)^p) ν := by
  let u:=@powerTilt n l g ε c R
  have nn (x) : 0≤u x:=powerTilt_nn l g ep c R x
  have m : Measurable u:=powerTilt_meas ..
  have pow (p : ℝ) (hp : 0≤p) : Integrable (fun x=>(u x)^p) ν := by
    apply (integrable_const ((((1+|l|)*(1+max R 0))^g)^p)).mono' (m.pow_const p).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (nn _) _)]
    exact Real.rpow_le_rpow (nn _) (cap_bound _ _ _ hg ep e1 _) hp
  refine ⟨by simpa [u] using pow 1 zero_le_one,?_,pow⟩
  apply ((integrable_const (1:ℝ) (μ:=ν)).add ((pow 2 (by norm_num)).div_const (2-1))).mono' (m.mul m.log).aestronglyMeasurable
  exact .of_forall fun x=>mul_log_bound (nn x) (by norm_num : (1:ℝ)<2)

theorem cap_convex {n : ℕ} (c R : ℝ) : Convex ℝ (@powerCap n c R) := by
  intro x hx y hy v w hv hw sum
  refine ⟨?_,?_⟩
  · apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv,abs_of_nonneg hw]
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hv,mul_le_mul_of_nonneg_left hy.1 hw, congrArg (·*R) sum]
  · change c≤v*coord x+w*coord y
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hv,mul_le_mul_of_nonneg_left hy.2 hw,congrArg (·*c) sum]

theorem normalized_shape {n : ℕ} (ν : Measure (Space n)) (l c R : ℝ) {g ε s : ℝ} (ep : 0≤ε)
    (gs : 0≤g*s) (gs1 : g*s≤1) (lc : l≤c) (Z : 0<moment ν (powerTilt l g ε c R) 1) :
    PowerConcave s (normalized ν (powerTilt l g ε c R)) := by
  let z:=moment ν (powerTilt l g ε c R) 1
  let u:=normalized ν (powerTilt l g ε c R)
  have pos : posSet u=powerCap c R := by
    ext x;by_cases h:x∈powerCap c R
    · simp [posSet,u,normalized,powerTilt,h,div_pos (base_pos l g ep x) Z]
    · simp [posSet,u,normalized,powerTilt,h]
  have value (x : Space n) (h:x∈powerCap c R) :
      (u x)^s=(1+ε*(coord x-l))^(g*s)/z^s := by
    have le : 0≤coord x-l:=by linarith [h.2]
    dsimp [u,normalized];rw [powerTilt,indicator_of_mem h,Real.div_rpow (base_pos l g ep x).le Z.le]
    unfold powerBase;rw [max_eq_left le,←Real.rpow_mul (by positivity)]
  change ConcaveOn ℝ (posSet u) _
  rw [pos];refine ⟨cap_convex c R,?_⟩
  intro x hx y hy v w hv hw sum
  have hz:=cap_convex c R hx hy hv hw sum
  change v • (u x)^s+w • (u y)^s≤(u (v • x+w • y))^s
  rw [value _ hx,value _ hy,value _ hz]
  have xn : 0≤1+ε*(coord x-l):=by have:=hx.2;nlinarith [mul_nonneg ep (sub_nonneg.mpr (lc.trans hx.2))]
  have yn : 0≤1+ε*(coord y-l):=by nlinarith [mul_nonneg ep (sub_nonneg.mpr (lc.trans hy.2))]
  have H:=(Real.concaveOn_rpow gs gs1).2 (show 1+ε*(coord x-l)∈Ici 0 from xn)
    (show 1+ε*(coord y-l)∈Ici 0 from yn) hv hw sum
  simp only [smul_eq_mul] at H ⊢
  have arg : 1+ε*(coord (v • x+w • y)-l)=v*(1+ε*(coord x-l))+w*(1+ε*(coord y-l)) := by
    change 1+ε*((v*coord x+w*coord y)-l)=_
    rw [show w=1-v by linarith];ring
  rw [arg,←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right H (Real.rpow_nonneg Z.le _)

def criticalConstant (n : ℕ) (a b ε : ℝ) :=
  refFactor n a b*(2:ℝ)^(-a)*((1/4:ℝ)^(n+1)*volume.real (ball (0 : Space n) 1))*(ε/4)^(exponent n a b)

theorem criticalConstant_pos (n : ℕ) {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b) (he : 0<ε) :
    0<criticalConstant n a b ε := by
  have ballpos : 0<volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' (measure_ball_lt_top.ne)
  unfold criticalConstant;have:=refFactor_pos n ha hb hk;positivity

/-- At the critical exponent each geometric shell contributes a fixed positive mass. -/
theorem shell_lower (n : ℕ) {a b ε R : ℝ} (ha : 0<a) (hb : 0<b) (he : 0<ε) (hr : 1≤R) :
    criticalConstant n a b ε ≤ (reference n a b).real (ball (capCenter n (1/2) R) (capRadius (1/2) R)) *
      (ε/4*R)^(exponent n a b) := by
  let A:=ball (capCenter n (1/2) R) (capRadius (1/2) R)
  have rp : 0<R:=zero_lt_one.trans_le hr
  have pts (x) (hx:x∈A):=cap_points n (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) rp x hx
  have lower:=(measure_reference_bounds ha hb (A:=A) measurableSet_ball (fun x hx=>(pts x hx).1)).1
  have hbR : 1≤R^b:=Real.one_le_rpow hr hb.le
  have profile_bound : (2:ℝ)^(-a)*R^(-a*b)≤profile a b R := by
    have h:=Real.rpow_le_rpow_of_nonpos (show 0<1+R^b by positivity) (show 1+R^b≤2*R^b by linarith) (neg_nonpos.mpr ha.le)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg rp.le _),←Real.rpow_mul rp.le] at h
    simpa [profile,mul_comm b,neg_mul] using h
  have factor : 0≤refFactor n a b:=ENNReal.toReal_nonneg
  have m:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right profile_bound (measureReal_nonneg (μ:=volume) (s:=A))) factor
  have total:=mul_le_mul_of_nonneg_right (m.trans lower) (Real.rpow_nonneg (show 0≤ε/4*R by positivity) (exponent n a b))
  apply le_trans (le_of_eq ?_) total
  rw [show volume.real A=_ from cap_volume n (by norm_num : (1/2:ℝ)<1) rp,Real.mul_rpow (by positivity) rp.le]
  have cancel : R^(-a*b)*(R^(n+1)*R^(exponent n a b))=1 := by
    rw [←Real.rpow_natCast R (n+1),←Real.rpow_add rp,←Real.rpow_add rp]
    simp [exponent]
  unfold criticalConstant
  norm_num only [show ((1-(1/2:ℝ))/2)=(1/4:ℝ) by norm_num]
  linear_combination (norm:=ring_nf) -(refFactor n a b*2^(-a)*((1/4:ℝ)^(n+1)*volume.real (ball (0 : Space n) 1))*(ε/4)^(exponent n a b))*cancel

theorem shell_increment (n : ℕ) {a b ε g q l c R : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (he : 0<ε) (e1 : ε≤1) (hg : 0<g) (hq : 0<q) (eq : g*q=exponent n a b)
    (hr : 1≤R) (hl : l≤R) (hc : c≤R) :
    moment (reference n a b) (powerTilt l g ε c R) q+criticalConstant n a b ε ≤
    moment (reference n a b) (powerTilt l g ε c (4*R)) q := by
  let ν:=reference n a b
  letI : IsProbabilityMeasure ν:=reference_probability n ha hb hk
  let D:=4*R
  let A:=ball (capCenter n (1/2) D) (capRadius (1/2) D)
  let K:=(ε/4*D)^(exponent n a b)
  have dp : 0<D:=by change 0<4*R;linarith
  have big : 1≤D:=by dsimp [D];linarith
  have Aint : Integrable (A.indicator (fun _=>K)) ν:=(integrable_const K).indicator measurableSet_ball
  let f (r : ℝ) (x : Space n):=(powerTilt l g ε c r x)^q
  have ii (r : ℝ):Integrable (f r) ν := (powerTilt_stats (ν:=ν) l c r hg.le he.le e1).2.2 q hq.le
  have cmp (x : Space n) : f R x+A.indicator (fun _=>K) x≤f D x := by
    by_cases h:x∈A
    · obtain ⟨nr,co⟩:=cap_points n (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) dp x h
      have high : R<coord x:=by dsimp [D] at co;linarith
      have old : x∉powerCap c R:=fun hx=>not_lt.mpr ((coord_le x).trans hx.1) high
      have new : x∈powerCap c D:=⟨nr,hc.trans high.le⟩
      simp only [f,powerTilt,indicator_of_mem h,indicator_of_notMem old,Real.zero_rpow hq.ne',zero_add,indicator_of_mem new]
      rw [powerBase,←Real.rpow_mul (by positivity),eq]
      apply Real.rpow_le_rpow (by dsimp [D];positivity) _ hk.le
      have diff : D/4≤coord x-l:=by dsimp [D] at co ⊢;linarith
      have z:=mul_le_mul_of_nonneg_left (diff.trans (le_max_left (coord x-l) 0)) he.le
      linarith
    · rw [indicator_of_notMem h,add_zero]
      by_cases o:x∈powerCap c R
      · have n':x∈powerCap c D:=⟨o.1.trans (by dsimp [D];linarith),o.2⟩
        simp [f,powerTilt,o,n']
      · change (powerTilt l g ε c R x)^q≤(powerTilt l g ε c D x)^q
        rw [show powerTilt l g ε c R x=0 from indicator_of_notMem o _,Real.zero_rpow hq.ne'];exact Real.rpow_nonneg (powerTilt_nn l g he.le c D x) _
  have m:=integral_mono ((ii R).add Aint) (ii D) cmp
  change (∫x,f R x+A.indicator (fun _=>K) x ∂ν)≤∫x,f D x ∂ν at m
  rw [integral_add (ii R) Aint,integral_indicator_const _ measurableSet_ball,smul_eq_mul] at m
  exact (add_le_add (le_refl _) (shell_lower n ha hb he big)).trans m

theorem high_power_cap (n : ℕ) {a b ε g q : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (he : 0<ε) (e1 : ε≤1) (hg : 0<g) (hq : 0<q) (eq : g*q=exponent n a b)
    (l c N T : ℝ) : ∃R : ℝ,N≤R ∧ T<moment (reference n a b) (powerTilt l g ε c R) q := by
  let B:=max N (max 1 (max l c))
  have Nle : N≤B:=le_max_left .. 
  have one : 1≤B:=(le_max_left ..).trans (le_max_right ..)
  have le_l : l≤B:=(le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have le_c : c≤B:=(le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let R (j : ℕ):=(4:ℝ)^j*B
  have bound (j) : B≤R j:=by dsimp [R];exact le_mul_of_one_le_left (zero_le_one.trans one) (one_le_pow₀ (by norm_num))
  let K:=criticalConstant n a b ε
  have pos : 0<K:=criticalConstant_pos n ha hb hk he
  let M (j):=moment (reference n a b) (powerTilt l g ε c (R j)) q
  have inc (j : ℕ) : M j+K≤M (j+1) := by
    have h:=shell_increment n ha hb hk he e1 hg hq eq (one.trans (bound j)) (le_l.trans (bound j)) (le_c.trans (bound j))
    simpa [M,R,pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
  have acc (j : ℕ) : M 0+j*K≤M j := by
    induction j with
    | zero=>simp
    | succ j ih=>have:=inc j;push_cast;linarith
  obtain ⟨j,hj⟩:=exists_nat_gt ((T-M 0)/K)
  exact ⟨R j,Nle.trans (bound j),by have z:=(div_lt_iff₀ pos).mp hj;linarith [acc j]⟩

def slope (j : ℕ) : ℝ := (radius j)⁻¹
theorem slope_pos (j : ℕ) : 0<slope j:=by unfold slope radius;positivity
theorem slope_le (j : ℕ) : slope j≤1:=by unfold slope;rw [inv_le_one₀ (by unfold radius;positivity)];unfold radius;linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem powerTilt_limit {n : ℕ} (l g c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop) (x : Space n) :
    Tendsto (fun j=>powerTilt l g (slope j) c (R j) x) atTop (𝓝 (if c≤coord x then 1 else 0)) := by
  have sl : Tendsto slope atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have z : Tendsto (fun j=>1+slope j*max (coord x-l) 0) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add (sl.mul_const (max (coord x-l) 0))
  by_cases hc:c≤coord x
  · rw [if_pos hc]
    have p:=z.rpow_const (p:=g) (Or.inl one_ne_zero)
    simp only [Real.one_rpow] at p;apply p.congr'
    filter_upwards [big.eventually (eventually_ge_atTop ‖x‖)] with j hj
    simp [powerTilt,powerCap,hj,hc,powerBase]
  · simp [powerTilt,powerCap,hc]

theorem poly_majorant {n : ℕ} {a b g t : ℝ} (ha : 0<a) (hb : 0<b) (hg : 0<g) (ht : 0<t)
    (sub : g*t<exponent n a b) (l : ℝ) :
    ∃F : Space n→ℝ,Integrable F (reference n a b) ∧ ∀j c R x,(powerTilt l g (slope j) c R x)^t≤F x := by
  let D:=(1+|l|)^(g*t)
  refine ⟨fun x=>D*(1+‖x‖)^(g*t),(reference_poly n ha hb (mul_nonneg hg.le ht.le) sub).const_mul D,?_⟩
  intro j c R x
  by_cases h:x∈powerCap c R
  · rw [powerTilt,indicator_of_mem h]
    have z:=Real.rpow_le_rpow (base_pos l g (slope_pos j).le x).le (base_bound l hg.le (slope_pos j).le (slope_le j) x) ht.le
    rwa [←Real.rpow_mul (by positivity : 0≤(1+|l|)*(1+‖x‖)),Real.mul_rpow (by positivity) (by positivity)] at z
  · rw [powerTilt,indicator_of_notMem h,Real.zero_rpow ht.ne'];unfold D;positivity

theorem small_order_limit {n : ℕ} {a b g t : ℝ} (ha : 0<a) (hb : 0<b) (hg : 0<g) (ht : 0<t)
    (sub : g*t<exponent n a b) (l c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop) :
    Tendsto (fun j=>moment (reference n a b) (powerTilt l g (slope j) c (R j)) t) atTop (𝓝 (mass (reference n a b) c)) := by
  obtain ⟨F,int,bound⟩:=poly_majorant ha hb hg ht sub l
  rw [mass_eq_integral]
  apply tendsto_integral_of_dominated_convergence F (fun _=>((powerTilt_meas ..).pow_const t).aestronglyMeasurable) int
  · intro j;filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (powerTilt_nn l g (slope_pos j).le c (R j) x) _)] using bound j c (R j) x
  · filter_upwards with x
    have h:=(powerTilt_limit l g c big x).rpow_const (p:=t) (.inr ht.le)
    by_cases e:c≤coord x <;> simpa [e,Real.zero_rpow ht.ne'] using h

theorem small_entropy_limit {n : ℕ} {a b g : ℝ} (ha : 0<a) (hb : 0<b) (hg : 0<g)
    (sub : g<exponent n a b) (l c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop) :
    Tendsto (fun j=>logMoment (reference n a b) (powerTilt l g (slope j) c (R j))) atTop (𝓝 0) := by
  let t:=(1+exponent n a b/g)/2
  have ht : 1<t:=by unfold t;have h:=(lt_div_iff₀ hg).mpr (show 1*g<exponent n a b by simpa);linarith
  have tk : g*t<exponent n a b:=by dsimp [t];field_simp; nlinarith
  obtain ⟨F,int,bound⟩:=poly_majorant ha hb hg (zero_lt_one.trans ht) tk l
  haveI := reference_probability n ha hb (hg.trans sub)
  have z : (∫_ : Space n,(0:ℝ) ∂reference n a b)=0:=integral_zero _ _;rw [←z]
  apply tendsto_integral_of_dominated_convergence (fun x=>1+F x/(t-1))
    (fun j=>((powerTilt_meas ..).mul (powerTilt_meas ..).log).aestronglyMeasurable) ((integrable_const _).add (int.div_const _))
  · intro j;filter_upwards with x
    exact (mul_log_bound (powerTilt_nn l g (slope_pos j).le c (R j) x) ht).trans (by gcongr;exact bound j c (R j) x)
  · filter_upwards with x
    have h:=Real.continuous_mul_log.continuousAt.tendsto.comp (powerTilt_limit l g c big x)
    by_cases e:c≤coord x <;> simpa [Function.comp_def,e] using h

theorem nested_power {n : ℕ} (l g ε R : ℝ) {v c : ℝ} (h : v≤c) (x : Space n) :
    powerTilt l g ε c R x=if c≤coord x then powerTilt l g ε v R x else 0 := by
  by_cases hc:c≤coord x
  · by_cases nr:‖x‖≤R <;> simp [powerTilt,powerCap,Set.indicator,hc,h.trans hc,nr]
  · simp [powerTilt,powerCap,hc]

theorem power_antitone {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν] {g ε t : ℝ}
    (g0 : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (s0 : 0<t) (l R : ℝ) : Antitone (fun c => moment ν (powerTilt l g ε c R) t) := by
  intro c v h
  apply integral_mono ((powerTilt_stats l v R g0 ep e1).2.2 t s0.le) ((powerTilt_stats l c R g0 ep e1).2.2 t s0.le)
  intro x;change powerTilt l g ε v R x ^ t ≤ powerTilt l g ε c R x ^ t;rw [nested_power l g ε R h];split
  · exact le_rfl
  · rw [Real.zero_rpow s0.ne'];exact Real.rpow_nonneg (powerTilt_nn l g ep _ R _) t

theorem power_integrals {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {g ε : ℝ} (g0 : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (l R : ℝ) (v r : ℝ) :
    (∀ s : ℝ,0<s → ContinuousOn (fun c => moment ν (powerTilt l g ε c R) s) (Icc v r)) ∧
    ContinuousOn (fun c => logMoment ν (powerTilt l g ε c R)) (Icc v r) := by
  constructor
  · intro s hs;apply (halfspace_continuous hν ((powerTilt_stats l v R g0 ep e1).2.2 s hs.le)).continuousOn.congr
    intro c hc;unfold moment;apply integral_congr_ae;filter_upwards with x;rw [nested_power l g ε R hc.1];split <;> simp [Real.zero_rpow hs.ne']
  · apply (halfspace_continuous hν (powerTilt_stats l v R g0 ep e1).2.1).continuousOn.congr
    intro c hc;unfold logMoment;apply integral_congr_ae;filter_upwards with x;rw [nested_power l g ε R hc.1];split <;> simp

theorem power_cutoff_continuous {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {g ε p : ℝ} (g0 : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (p0 : 0<p) (l R : ℝ) (v r : ℝ)
    (zr : 0<moment ν (powerTilt l g ε r R) 1) (pr : 0<moment ν (powerTilt l g ε r R) p) :
    ContinuousOn (fun c => divergence p ν (normalized ν (powerTilt l g ε c R))) (Icc v r) := by
  have zz (c : ℝ) (h : c∈Icc v r) := zr.trans_le (power_antitone g0 ep e1 one_pos l R h.2)
  have pp (c : ℝ) (h : c∈Icc v r) := pr.trans_le (power_antitone g0 ep e1 p0 l R h.2)
  obtain ⟨cs,cl⟩ := power_integrals hν g0 ep e1 l R v r
  have Z := cs 1 one_pos
  by_cases eq : p=1
  · subst p;apply ((cl.div Z (fun c h => (zz c h).ne')).sub (Z.log (fun c h => (zz c h).ne'))).congr
    intro c h;simp only [divergence,if_pos rfl]
    exact relative_log_formula ν _ (zz c h) (powerTilt_stats l c R g0 ep e1).1 (powerTilt_stats l c R g0 ep e1).2.1
  · have den := Z.rpow_const (p:=p) (fun c h => Or.inl (zz c h).ne')
    have lp := ((cs p p0).div den (fun c h => (Real.rpow_pos_of_pos (zz c h) p).ne')).log
      (fun c h => (div_pos (pp c h) (Real.rpow_pos_of_pos (zz c h) _)).ne')
    apply (lp.div_const (p-1)).congr
    intro c h;simp only [divergence,if_neg eq,relative_power_formula ν (powerTilt l g ε c R) (powerTilt_nn l g ep c R) (zz c h),Pi.div_apply]


theorem power_divergence_limit (n : ℕ) {a b γ p : ℝ} (a0 : 0<a) (b0 : 0<b) (g0 : 0<γ) (p0 : 0<p)
    (h1 : γ<exponent n a b) (hp : p*γ<exponent n a b) (l c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop)
    (mpos : 0<(reference n a b).real {x | c≤coord x}) :
    Tendsto (fun k => divergence p (reference n a b) (normalized (reference n a b) (powerTilt l γ (slope k) c (R k))))
      atTop (𝓝 (-Real.log ((reference n a b).real {x | c≤coord x}))) := by
  let ν := reference n a b
  let m := ν.real {x | c≤coord x}
  have mp : 0<m := mpos
  letI : IsProbabilityMeasure ν := reference_probability n a0 b0 (g0.trans h1)
  have ll : Tendsto (fun k => moment ν (powerTilt l γ (slope k) c (R k)) 1) atTop (𝓝 m) :=
    small_order_limit a0 b0 g0 one_pos (by simpa using h1) l c big
  have pp : Tendsto (fun k => moment ν (powerTilt l γ (slope k) c (R k)) p) atTop (𝓝 m) := small_order_limit a0 b0 g0 p0 (by simpa [mul_comm] using hp) l c big
  have ev := ll.eventually (lt_mem_nhds mp)
  by_cases eq : p=1
  · subst p;have lo := small_entropy_limit a0 b0 g0 h1 l c big
    have lim := (lo.div ll mp.ne').sub (ll.log mp.ne')
    apply (show Tendsto _ _ (𝓝 (-Real.log m)) from by simpa using lim).congr'
    filter_upwards [ev] with k hk
    simp only [divergence,if_pos rfl]
    exact (relative_log_formula ν _ hk (powerTilt_stats (ν:=ν) l c (R k) g0.le (slope_pos k).le (slope_le k)).1 (powerTilt_stats (ν:=ν) l c (R k) g0.le (slope_pos k).le (slope_le k)).2.1).symm
  · have lim := ((pp.div (ll.rpow_const (Or.inl mp.ne')) (Real.rpow_pos_of_pos mp p).ne').log (div_pos mp (Real.rpow_pos_of_pos mp p)).ne').div_const (p-1)
    have eqm : Real.log (m/m^p)/(p-1) = -Real.log m := by
      rw [Real.log_div mp.ne' (Real.rpow_pos_of_pos mp _).ne',Real.log_rpow mp]
      field_simp [sub_ne_zero.mpr eq];ring
    rw [eqm] at lim
    apply lim.congr';filter_upwards [ev] with k hk
    change Real.log (moment ν (powerTilt l γ (slope k) c (R k)) p/(moment ν (powerTilt l γ (slope k) c (R k)) 1)^p)/(p-1)=divergence p ν _
    rw [divergence,if_neg eq,relative_power_formula ν (powerTilt l γ (slope k) c (R k)) (powerTilt_nn l γ (slope_pos k).le c (R k)) hk]

/-- One finite bound applies to every normalized density in the stated class, and
every higher-order moment in that class is finite. -/
def FinitePowerComparison {n : ℕ} (ν : Measure (Space n)) (s p q d : ℝ) : Prop :=
  ∃K : ℝ,∀u : Space n→ℝ,Prescribed ν p d u → PowerConcave s u →
    Integrable (fun x=>(u x)^q) ν ∧ divergence q ν u≤K

theorem subcritical_comparison {n : ℕ} {a b p q d s : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (hp : 0<p) (hq : 1<q) (hs : 0<s) (sub : q<s*exponent n a b) :
    FinitePowerComparison (reference n a b) s p q d := by
  let ν:=reference n a b
  let t:=q/s
  have tq : 0<t:=div_pos (zero_lt_one.trans hq) hs
  have small : t<exponent n a b:=(div_lt_iff₀ hs).mpr (by linarith [sub])
  obtain ⟨C,Cp,H⟩:=polynomial_growth ha hb hk hp hs (d:=d)
  let F:=fun x : Space n=>(C^q*2^t)*(1+‖x‖)^t
  have hi : Integrable F ν:=(reference_poly n ha hb tq.le small).const_mul _
  let M:=max 1 (∫x,F x ∂ν)
  have pm : 0<M:=zero_lt_one.trans_le (le_max_left ..)
  refine ⟨log M/(q-1),?_⟩
  intro u A shape
  have bd (x : Space n) : (u x)^q≤F x := by
    have z:=Real.rpow_le_rpow (A.nonnegative x) (H u A shape x) (zero_lt_one.trans hq).le
    rw [Real.mul_rpow Cp.le (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity : 0≤2+‖x‖),
      show 1/s*q=t by dsimp [t];ring] at z
    have r:=Real.rpow_le_rpow (show 0≤2+‖x‖ by positivity)
      (show 2+‖x‖≤2*(1+‖x‖) by linarith [norm_nonneg x]) tq.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at r
    exact z.trans (by simpa [F,mul_assoc] using mul_le_mul_of_nonneg_left r (Real.rpow_nonneg Cp.le q))
  have iu : Integrable (fun x=>(u x)^q) ν := hi.mono' (A.measurable.pow_const q).aestronglyMeasurable
    (.of_forall fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (A.nonnegative x) _)] using bd x)
  refine ⟨iu,?_⟩
  rw [divergence,if_neg hq.ne']
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq.le)
  have mm : moment ν u q≤M:=(integral_mono iu hi bd).trans (le_max_right ..)
  have nn : 0≤moment ν u q:=integral_nonneg (fun x=>Real.rpow_nonneg (A.nonnegative x) q)
  rcases nn.eq_or_lt with z|z
  · change 0=moment ν u q at z;rw [←z,Real.log_zero];exact Real.log_nonneg (le_max_left ..)
  · exact Real.log_le_log z mm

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
