module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
namespace FifthDisk
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

def angleWeight (a t : ℝ) := (1+a*cos (5*t))/(2*π)
def arc := Ioo (-π) π
def angles (a : ℝ) : Measure ℝ := (volume.restrict arc).withDensity (fun t => ENNReal.ofReal (angleWeight a t))

theorem weight_nonneg {a : ℝ} (ha : |a|≤1) (t : ℝ) : 0≤angleWeight a t := by
  apply div_nonneg _ (by positivity)
  have := (neg_abs_le (a*cos (5*t))).trans' (neg_le_neg (show |a*cos (5*t)|≤1 by
    rw [abs_mul]; exact (mul_le_mul ha (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
  linarith

theorem weight_cont (a : ℝ) : Continuous (angleWeight a) := by unfold angleWeight;fun_prop

theorem restrictedArc : volume.restrict arc=volume.restrict (Ioc (-π) π) := Measure.restrict_congr_set Ioo_ae_eq_Ioc

theorem angle_integral {a : ℝ} (ha : |a|≤1) (F : ℝ→ℝ) :
    (∫ t,F t ∂angles a) = ∫ t in -π..π,angleWeight a t*F t := by
  unfold angles
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop [angleWeight]) (by simp),
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),←restrictedArc]
  simp [ENNReal.toReal_ofReal (weight_nonneg ha _),smul_eq_mul,weight_nonneg ha]

theorem sin5angle (t : ℝ) : HasDerivAt (fun t => sin (5*t)/5) (cos (5*t)) t := by
  convert (((hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul 5)).div_const 5) using 1 <;> simp <;> ring

theorem int_weight (a u v : ℝ) : (∫ t in u..v,angleWeight a t)=
    ((v-u)+a/5*(sin (5*v)-sin (5*u)))/(2*π) := by
  let f (t : ℝ) := (t+a*(sin (5*t)/5))/(2*π)
  have der (t : ℝ) : HasDerivAt f (angleWeight a t) t := by
    simpa [f,angleWeight] using ((hasDerivAt_id t).add ((sin5angle t).const_mul a)).div_const (2*π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) ((weight_cont a).intervalIntegrable ..)]
  dsimp [f];ring

theorem sin5pi : sin (5*π)=0 := by simpa using sin_nat_mul_pi 5

theorem int_whole (a : ℝ) : (∫ t in -π..π,angleWeight a t)=1 := by
  rw [int_weight, mul_neg, sin_neg,sin5pi]; field_simp; ring

theorem prob_angles {a : ℝ} (ha : |a|≤1) : IsProbabilityMeasure (angles a) := by
  have i : Integrable (angleWeight a) (volume.restrict arc) := by
    rw [restrictedArc]; exact ((weight_cont a).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  constructor
  rw [angles,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (weight_nonneg ha)),restrictedArc,
    ←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),int_whole,ENNReal.ofReal_one]

theorem weight_period (a : ℝ) : Function.Periodic (angleWeight a) (2*π) := by
  intro t
  unfold angleWeight
  have e : 5*(t+2*π) = 5*t+5*(2*π) := by ring
  rw [e, show (5:ℝ)*(2*π) = (5:ℕ) • (2*π) by simp,cos_periodic.nsmul 5]

theorem obtuse_int (a s : ℝ) : (∫ t in -π..π, if cos (t-s)≤0 then angleWeight a t else 0) =
    (π-2*a/5*cos (5*s))/(2*π) := by
  let f := fun t => if cos (t-s)≤0 then angleWeight a t else 0
  have per : Function.Periodic f (2*π) := by
    intro t; simp only [f,show t+2*π-s=t-s+2*π by ring,cos_periodic _,weight_period a t]
  let u:=s+π/2
  let v:=s+3*π/2
  let w:=s+5*π/2
  have uv : u≤v := by dsimp [u,v];linarith [pi_pos]
  have vw : v≤w := by dsimp [w,v];linarith [pi_pos]
  have split : IntervalIntegrable f volume u v ∧ IntervalIntegrable f volume v w := by
    have h (q r : ℝ) : IntervalIntegrable f volume q r := by
      have : f=({t : ℝ | cos (t-s)≤0}).indicator (angleWeight a) := by funext t; rfl
      rw [this,intervalIntegrable_iff]; apply ((weight_cont a).intervalIntegrable q r (μ:=volume)).def'.indicator
      exact measurableSet_le (by fun_prop) measurable_const
    exact ⟨h u v,h v w⟩
  have first : (∫ t in u..v,f t)=∫ t in u..v,angleWeight a t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le uv] at ht
    simp [f,cos_nonpos_of_pi_div_two_le_of_le (by dsimp [u] at ht;linarith [ht.1] : π/2≤t-s)
        (by dsimp [v] at ht;linarith [ht.2] : t-s≤π+π/2)]
  have second : (∫ t in v..w,f t)=0 := by
    rw [intervalIntegral.integral_of_le vw,←setIntegral_congr_set (Ioo_ae_eq_Ioc (μ:=volume))]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have h : 0<cos (t-s) := by
      rw [←cos_periodic.sub_eq (t-s)]
      apply cos_pos_of_mem_Ioo; constructor <;> dsimp [w,v] at ht <;> linarith [ht.1,ht.2]
    simp [f,not_le.mpr h]
  change (∫ t in -π..π,f t)=_
  have shift := per.intervalIntegral_add_eq (-π) u
  rw [show -π+2*π=π by ring,show u+2*π=w by dsimp [u,w];ring] at shift
  rw [shift,
    ←intervalIntegral.integral_add_adjacent_intervals split.1 split.2,first,second,add_zero,int_weight]
  have l : sin (5*u)=cos (5*s) := by
    rw [show 5*u=(5*s+π/2)+2*π by dsimp [u];ring,sin_periodic,sin_add_pi_div_two]
  have r : sin (5*v)= -cos (5*s) := by
    rw [show 5*v=(5*s-π/2)+(4:ℕ) • (2*π) by dsimp [v];simp;ring,sin_periodic.nsmul 4,sin_sub]; simp
  rw [r,l]; dsimp [v,u];ring

def obtuseAngles := {p : ℝ×ℝ | cos (p.2-p.1)≤0}

theorem obtuse_meas : MeasurableSet obtuseAngles := measurableSet_le (by fun_prop) measurable_const

theorem obtuse_slice {a : ℝ} (ha : |a|≤1) (s : ℝ) :
    (∫ t, obtuseAngles.indicator (1 : ℝ×ℝ→ℝ) (s,t) ∂angles a) =
    (π-2*a/5*cos (5*s))/(2*π) := by
  rw [angle_integral ha]
  refine Eq.trans ?_ (obtuse_int a s)
  apply intervalIntegral.integral_congr;intro t _
  by_cases h : cos (t-s)≤0 <;> simp [obtuseAngles,Set.indicator,h]

theorem int_cos5 : (∫ t in -π..π,cos (5*t))=0 := by
  rw [intervalIntegral.integral_comp_mul_left cos (by norm_num : (5:ℝ)≠0),integral_cos,mul_neg,sin_neg,sin5pi];simp

theorem int_cos5_sq : (∫ t in -π..π,cos (5*t)^2)=π := by
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => cos t^2) (by norm_num : (5:ℝ)≠0),integral_cos_sq,mul_neg,sin_neg,sin5pi];simp

theorem cos5_mean {a : ℝ} (ha : |a|≤1) : (∫ t,cos (5*t) ∂angles a)=a/2 := by
  rw [angle_integral ha]
  have eq (t : ℝ) : angleWeight a t*cos (5*t)=(1/(2*π))*(cos (5*t)+a*cos (5*t)^2) := by unfold angleWeight;ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,int_cos5,int_cos5_sq]
  field_simp;ring

theorem angular_coverage {a : ℝ} (ha : |a|≤1) :
    ((angles a).prod (angles a)).real obtuseAngles=1/2-a^2/(10*π) := by
  letI := prob_angles ha
  rw [←integral_indicator_one obtuse_meas,integral_prod (obtuseAngles.indicator (1 : ℝ×ℝ→ℝ)) (show Integrable _ ((angles a).prod (angles a)) from (integrable_const (1:ℝ)).indicator obtuse_meas)]
  simp_rw [obtuse_slice ha]
  have int : Integrable (fun t => cos (5*t)) (angles a) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using abs_cos_le_one (5*t))
  rw [integral_div,integral_sub (integrable_const _) (int.const_mul _),integral_const,integral_const_mul,cos5_mean ha]
  simp;field_simp;ring

end FifthDisk
