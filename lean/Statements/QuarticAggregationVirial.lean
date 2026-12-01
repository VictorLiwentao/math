module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section

section
namespace QuarticAggregation
open Set MeasureTheory Real Metric
open scoped ENNReal
def raw (b r : ℝ) := r^4/4-(if b=0 then log r else r^b/b)
def cost (b r : ℝ) : ℝ≥0∞ := if r=0 ∧ b≤0 then ⊤ else ENNReal.ofReal (raw b r-raw b 1)

theorem raw_derivative (b : ℝ) {r : ℝ} (rp : 0<r) : HasDerivAt (raw b) (r^3-r^(b-1)) r := by
  have hd := (hasDerivAt_pow 4 r).div_const 4
  by_cases z : b=0
  · subst b
    rw [show raw 0 = (fun t : ℝ => t^4/4)-Real.log from funext (fun x => by simp [raw])]
    simpa [Real.rpow_neg_one] using hd.sub (Real.hasDerivAt_log rp.ne')
  · rw [show raw b = (fun t : ℝ => t^4/4)-(fun t : ℝ => t^b/b) from funext (fun x => by simp [raw,z])]
    convert hd.sub ((Real.hasDerivAt_rpow_const (x:=r) (p:=b) (Or.inl rp.ne')).div_const b) using 1 <;> norm_num <;> field_simp
theorem raw_minimum {b r : ℝ} (bl : b<4) (rp : 0<r) : raw b 1≤raw b r := by
  by_cases le : r≤1
  · apply (antitoneOn_of_deriv_nonpos (convex_Icc r 1) ?_ ?_ ?_) ⟨le_rfl,le⟩ ⟨le,le_rfl⟩ le
    · exact fun x hx => (raw_derivative b (rp.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc];exact fun x hx => (raw_derivative b (rp.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(raw_derivative b (rp.trans hx.1)).deriv]
      apply sub_nonpos.mpr
      rw [←rpow_natCast x 3]
      exact rpow_le_rpow_of_exponent_ge (rp.trans hx.1) hx.2.le (by norm_num;linarith)
  · have le := le_of_not_ge le
    apply (monotoneOn_of_deriv_nonneg (convex_Icc 1 r) ?_ ?_ ?_) ⟨le_rfl,le⟩ ⟨le,le_rfl⟩ le
    · exact fun x hx => (raw_derivative b (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc];exact fun x hx => (raw_derivative b (zero_lt_one.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(raw_derivative b (zero_lt_one.trans hx.1)).deriv]
      apply sub_nonneg.mpr
      rw [←rpow_natCast x 3]
      exact rpow_le_rpow_of_exponent_le hx.1.le (by norm_num;linarith)

theorem cost_real_eq {b r : ℝ} (bl : b<4) (rn : 0≤r) (regular : r≠0 ∨ 0<b) :
    (cost b r).toReal=raw b r-raw b 1 := by
  rw [cost,if_neg (by rcases regular with h|h <;> simp [*])]
  apply ENNReal.toReal_ofReal
  apply sub_nonneg.mpr
  by_cases z : r=0
  · subst r
    have p : 0<b := regular.resolve_left (by simp)
    simp only [raw,Real.zero_rpow p.ne',Real.one_rpow,if_neg p.ne']
    have t : (1:ℝ)/4<1/b := one_div_lt_one_div_of_lt p bl
    norm_num [one_div] at *
    linarith
  exact raw_minimum bl (lt_of_le_of_ne rn (Ne.symm z))

/-- The extended pair energy, after subtracting W(1) from the kernel. The
positive constant factor 1/2 in the customary energy does not change minimizers. -/
def energy {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻x,∫⁻y,cost b (dist x y) ∂μ ∂μ
def minimizes {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → energy b μ≤energy b ν

theorem cost_one (b : ℝ) : cost b 1=0 := by simp [cost]
theorem cost_zero_infinite {b : ℝ} (bb : b≤0) : cost b 0=⊤ := by simp [cost,bb]
theorem cost_zero_pos {b : ℝ} (bp : 0<b) (bl : b<4) : 0<cost b 0 ∧ cost b 0≠⊤ := by
  have l := one_div_lt_one_div_of_lt bp bl
  simp only [cost,not_le_of_gt bp,and_false,if_false,raw,if_neg bp.ne',Real.zero_rpow bp.ne',Real.one_rpow]
  constructor
  · apply ENNReal.ofReal_pos.mpr
    norm_num [one_div] at *
    linarith
  · exact ENNReal.ofReal_ne_top

theorem atom_forces_infinite {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {b : ℝ} (bb : b≤0) (μ : Measure E) (x : E) (hx : μ {x}≠0) : energy b μ=⊤ := by
  have s (f : E→ℝ≥0∞) : μ {x}* f x ≤∫⁻y,f y ∂μ := by
    calc _ = ∫⁻y in ({x}:Set E),f y ∂μ := by rw [Measure.restrict_singleton,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
         _ ≤ _ := setLIntegral_le_lintegral _ _
  have h : (∫⁻y,cost b (dist x y) ∂μ)=⊤ := top_unique (by simpa [cost_zero_infinite bb,hx] using s (fun y => cost b (dist x y)))
  exact top_unique (by simpa [energy,h,hx] using s (fun z => ∫⁻y,cost b (dist z y) ∂μ))

def twoPoints {E : Type*} [MeasurableSpace E] (x y : E) : Measure E := (2:ℝ≥0∞)⁻¹ • Measure.dirac x+(2:ℝ≥0∞)⁻¹ • Measure.dirac y
theorem twoPoints_probability {E : Type*} [MeasurableSpace E] (x y : E) : IsProbabilityMeasure (twoPoints x y) := by
  constructor
  simpa [twoPoints,div_eq_mul_inv] using ENNReal.add_halves 1
theorem twoPoints_energy {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {x y : E} (xy : dist x y=1) (b : ℝ) : energy b (twoPoints x y)=(2:ℝ≥0∞)⁻¹*cost b 0 := by
  simp only [energy,twoPoints,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac,
    dist_self,xy,show dist y x=1 by rw [dist_comm,xy],cost_one,mul_zero,add_zero,zero_add]
  rw [←add_mul,show (2:ℝ≥0∞)⁻¹+2⁻¹=1 by simpa [div_eq_mul_inv] using ENNReal.add_halves 1,one_mul]
theorem point_mass_not_minimizer {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {b : ℝ} (bp : 0<b) (bl : b<4) (a x y : E) (xy : dist x y=1) : ¬minimizes b (Measure.dirac a) := by
  intro m
  have e := m.2 _ (twoPoints_probability x y)
  have hd : energy b (Measure.dirac a)=cost b 0 := by simp [energy]
  rw [hd,twoPoints_energy xy] at e
  have co := cost_zero_pos bp bl
  have lt : (2:ℝ≥0∞)⁻¹*cost b 0<1*cost b 0 := (show (2:ℝ≥0∞)⁻¹*cost b 0 < 1*cost b 0 by simpa [div_eq_mul_inv,mul_comm] using ENNReal.half_lt_self co.1.ne' co.2)
  exact (by simpa using lt : (2:ℝ≥0∞)⁻¹*cost b 0<cost b 0).not_ge e
end QuarticAggregation
end

section
namespace QuarticAggregation
open Real Filter MeasureTheory
open scoped Topology
theorem raw_growth {b : ℝ} (bl : b<4) :
    ∃ M : ℝ,1≤M ∧ ∀ r : ℝ, M≤r → r^4/8≤raw b r := by
  by_cases bp : 0<b
  · have e : 0<4-b := sub_pos.mpr bl
    have lim := tendsto_rpow_neg_atTop e
    have small := lim.eventually_lt_const (show 0<b/8 by linarith)
    obtain ⟨T,ht⟩ := eventually_atTop.mp small
    refine ⟨max 1 T,le_max_left ..,?_⟩
    intro r hr
    have rp := zero_lt_one.trans_le ((le_max_left ..).trans hr)
    have h := ht r ((le_max_right ..).trans hr)
    have diff : r^b=r^(-(4-b))*r^4 := by
      rw [←rpow_natCast r 4,←rpow_add rp]
      congr 1
      norm_num
    have p : 0≤r^4 := by positivity
    rw [raw,if_neg bp.ne',diff]
    have u := mul_le_mul_of_nonneg_right h.le p
    apply sub_nonneg.mp
    field_simp
    nlinarith
  by_cases bz : b=0
  · subst b
    refine ⟨2,by norm_num,?_⟩
    intro r hr
    have rp : 0<r := by linarith
    have l := log_le_sub_one_of_pos rp
    have pow : r^3≥2^3 := pow_le_pow_left₀ (by norm_num) hr _
    have h := mul_le_mul_of_nonneg_right pow rp.le
    simp [raw]
    nlinarith only [l,h]
  · refine ⟨1,le_rfl,?_⟩
    intro r hr
    have rp := zero_lt_one.trans_le hr
    have n := div_nonpos_of_nonneg_of_nonpos (rpow_nonneg rp.le b) (le_of_not_gt bp)
    rw [raw,if_neg bz]
    nlinarith [show 0≤r^4 by positivity]
theorem cost_coercive {b : ℝ} (bl : b<4) : ∃ C : ℝ,∀ r : ℝ,0≤r →
    r^4≤C+8*(cost b r).toReal := by
  obtain ⟨M,mp,large⟩ := raw_growth bl
  refine ⟨max (M^4) (8*raw b 1),?_⟩
  intro r rn
  by_cases mr : M≤r
  · have reg : r≠0 := (zero_lt_one.trans_le (mp.trans mr)).ne'
    rw [cost_real_eq bl rn (.inl reg)]
    linarith [large r mr,le_max_right (M^4) (8*raw b 1)]
  · exact (pow_le_pow_left₀ rn (le_of_not_ge mr) 4).trans
      ((le_max_left ..).trans (le_add_of_nonneg_right (by positivity)))
end QuarticAggregation
end

section
section
namespace QuarticAggregation
open Real MeasureTheory Set Metric Filter
open scoped Interval Topology
abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin (k+2))
def betaWeight (a h : ℝ) (t : ℝ) := (Ioo (0:ℝ) 1).indicator (fun s => s^(a-1)*(1-s)^(-h)) t

theorem beta_weight_integral {a h : ℝ} (ap : 0<a) (hh : h<1) :
    (∫t in Ioi 0,betaWeight a h t)=Gamma a * Gamma (1-h) / Gamma (a+(1-h)) := by
  rw [show (∫t in Ioi 0,betaWeight a h t)=∫t in (0:ℝ)..1,t^(a-1)*(1-t)^(-h) by
    unfold betaWeight
    rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr (fun _ hx => hx.1),
      ←integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le zero_le_one] ]
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  have eq : (∫ t in (0:ℝ)..1,((t^(a-1)*(1-t)^(-h) : ℝ):ℂ))=Complex.betaIntegral a (1-h) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    change ((x^(a-1)*(1-x)^(-h):ℝ):ℂ)=(x:ℂ)^((a:ℂ)-1)*(1-(x:ℂ))^(1-(h:ℂ)-1)
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast
    ring_nf
  rw [eq,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ap) (by simpa using (sub_pos.mpr hh))]
  rw [show 1-(h:ℂ)=((1-h:ℝ):ℂ) by push_cast; rfl,←Complex.ofReal_add]
  simp only [Complex.Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_mul]

def weight (h j r : ℝ) := if r<1 then r^(2*j)*(1-r^2)^(-h) else 0
def ballMoment (k : ℕ) (h j : ℝ) := ∫ x : Space k,weight h j ‖x‖
def polarConstant (k : ℕ) := ((k+2:ℝ)/2)*(volume : Measure (Space k)).real (ball 0 1)

theorem polarConstant_pos (k : ℕ) : 0<polarConstant k := by
  apply mul_pos (by positivity : (0:ℝ)<(k+2:ℝ)/2)
  exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' (measure_ball_lt_top ..).ne

theorem ball_moment_formula (k : ℕ) {h j : ℝ} (hh : h<1) (ja : 0<(k+2:ℝ)/2+j) :
    ballMoment k h j=polarConstant k*(Gamma ((k+2:ℝ)/2+j)*Gamma (1-h)/Gamma ((k+2:ℝ)/2+j+(1-h))) := by
  let d : ℝ := k+2
  let a := d/2+j
  have deg : Module.finrank ℝ (Space k)=k+2 := by simp [Space]
  have hcast : (((k+2:ℕ)-1:ℕ):ℝ)=d-1 := by rw [show k+2-1=k+1 by omega];dsimp [d];push_cast;ring
  have pt (r : ℝ) (hr : r∈Ioi 0) :
      r^(k+2-1:ℕ)*weight h j r=(1/2:ℝ)*((2*r^(2-1:ℝ)) • betaWeight a h (r^(2:ℝ))) := by
    rw [Real.rpow_two,show (2-1:ℝ)=1 by norm_num,rpow_one]
    by_cases rb : r<1
    · have rt : r^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hr,by nlinarith only [sq_nonneg (1-r),mul_pos (sub_pos.mpr rb) (add_pos hr zero_lt_one)]⟩
      rw [weight,if_pos rb,betaWeight,indicator_of_mem rt,←Real.rpow_natCast r (2:ℕ),←Real.rpow_mul hr.le,
        ←Real.rpow_natCast r (k+2-1),hcast,smul_eq_mul]
      have pp : 2*(a-1)=d-1+2*j-1 := by dsimp [a];ring
      push_cast
      rw [pp]
      calc _ = r^(d-1+2*j)*(1-r^(2:ℝ))^(-h) := by rw [rpow_add hr];ring
           _ = _ := by
             have split : r^(d-1+2*j)=r*r^(d-1+2*j-1) := by
               nth_rw 1 [show d-1+2*j=1+(d-1+2*j-1) by ring]
               rw [rpow_add hr,rpow_one]
             rw [split];ring
    · have rt : r^2∉Ioo (0:ℝ) 1 := fun z => by nlinarith [z.2,le_of_not_gt rb,sq_nonneg (r-1)]
      simp [weight,rb,betaWeight,rt]
  have integral := integral_comp_rpow_Ioi_of_pos (g:=betaWeight a h) (by norm_num : 0<(2:ℝ))
  rw [ballMoment,integral_fun_norm_addHaar volume (weight h j),deg]
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [setIntegral_congr_fun measurableSet_Ioi pt,integral_const_mul,integral,beta_weight_integral ja hh]
  unfold polarConstant
  ring

theorem moment_positive (k : ℕ) {h j : ℝ} (hh : h<1) (ja : 0<(k+2:ℝ)/2+j) : 0<ballMoment k h j := by
  rw [ball_moment_formula k hh ja]
  exact mul_pos (polarConstant_pos k) (div_pos (mul_pos (Gamma_pos_of_pos ja) (Gamma_pos_of_pos (sub_pos.mpr hh)))
    (Gamma_pos_of_pos (add_pos ja (sub_pos.mpr hh))))

theorem moment_recurrence (k : ℕ) {h j : ℝ} (hh : h<1) (ja : 0<(k+2:ℝ)/2+j) :
    ((k+2:ℝ)/2+j+(1-h))*ballMoment k h (j+1)=((k+2:ℝ)/2+j)*ballMoment k h j := by
  let a : ℝ := (k+2:ℝ)/2+j
  have pa : 0<a := ja
  have pp : 0<a+(1-h) := add_pos pa (sub_pos.mpr hh)
  rw [ball_moment_formula k hh (j:=j+1) (by linarith),ball_moment_formula k hh ja]
  rw [show (k+2:ℝ)/2+(j+1)=a+1 by dsimp [a];ring,show a+1+(1-h)=(a+(1-h))+1 by ring]
  rw [Gamma_add_one pa.ne',Gamma_add_one pp.ne']
  change (a+(1-h))*_ = a*(polarConstant k*(Gamma a*Gamma (1-h)/Gamma (a+(1-h))))
  field_simp
end QuarticAggregation
end

section
namespace QuarticAggregation
open Real MeasureTheory Set Metric Filter
open scoped Topology ENNReal
def lowerThreshold (d : ℝ) := (2+2*d-d^2)/(d+1)
def upperThreshold (d : ℝ) := (2+3*d-d^2)/(d+1)
def candidate (k : ℕ) (h A B : ℝ) (x : Space k) := A*weight h 0 ‖x‖+B*weight h 1 ‖x‖
def densityLaw (k : ℕ) (f : Space k→ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem candidate_measurable (k : ℕ) (h A B : ℝ) : Measurable (candidate k h A B) := by
  have mw (j : ℝ) : Measurable (fun x : Space k => weight h j ‖x‖) :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      ((measurable_norm.pow measurable_const).mul ((measurable_const.sub (measurable_norm.pow_const 2)).pow measurable_const)) measurable_const
  exact (measurable_const.mul (mw 0)).add (measurable_const.mul (mw 1))

theorem candidate_value {k : ℕ} (h A B : ℝ) {x : Space k} (hx : ‖x‖<1) :
    candidate k h A B x=(1-‖x‖^2)^(-h)*(A+B*‖x‖^2) := by
  unfold candidate weight
  norm_num [hx,Real.rpow_two]
  ring

theorem intercept_nonnegative {k : ℕ} {h A B : ℝ} (nn : ∀ᵐ x ∂volume,0≤candidate k h A B x) : 0≤A := by
  by_contra! neg
  let U : Set (Space k) := ball 0 1 ∩ {x | A+B*‖x‖^2<0}
  have ou : IsOpen U := isOpen_ball.inter (isOpen_lt (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))) continuous_const)
  have ne : U.Nonempty := ⟨0,by simpa [U] using neg⟩
  obtain ⟨x,nx,hx⟩ := (Measure.dense_of_ae nn).exists_mem_open ou ne
  have r : ‖x‖<1 := by simpa using hx.1
  have pp : 0<(1-‖x‖^2)^(-h) := rpow_pos_of_pos (by nlinarith only [mul_pos (sub_pos.mpr r) (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x))]) _
  have low := mul_neg_of_pos_of_neg pp hx.2
  rw [←candidate_value h A B r] at low
  exact low.not_ge nx

theorem dimension_parameters {d b : ℝ} (d2 : 2≤d) (bl : lowerThreshold d<b) (bu : b<upperThreshold d) :
    0<2-b ∧ 0<(d-(2-b))/2 ∧ (d-(2-b))/2<1 ∧ b<4 := by
  have dp : 0<d+1 := by linarith
  have lo := (div_lt_iff₀ dp).mp bl
  have up := (lt_div_iff₀ dp).mp bu
  have z : 0≤d*(d-2) := mul_nonneg (by linarith) (by linarith)
  have pa : b<2 := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_right e dp.le]
  have hl : 2-d<b := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_right e dp.le]
  have hh : b<4-d := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_right e dp.le]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem weight_integrable (k : ℕ) {h j : ℝ} (hh : h<1) (ja : 0<(k+2:ℝ)/2+j) :
    Integrable (fun x : Space k => weight h j ‖x‖) := by
  by_contra bad
  exact (moment_positive k hh ja).ne' (integral_undef bad)

theorem candidate_mass (k : ℕ) {h : ℝ} (hh : h<1) (A B : ℝ) :
    (∫x,candidate k h A B x) = A*ballMoment k h 0+B*ballMoment k h 1 := by
  unfold candidate
  rw [integral_add ((weight_integrable k hh (j:=0) (by positivity)).const_mul A)
    ((weight_integrable k hh (j:=1) (by positivity)).const_mul B),integral_const_mul,integral_const_mul]
  rfl
theorem candidate_moment (k : ℕ) {h : ℝ} (hh : h<1) (A B : ℝ) :
    (∫x : Space k,‖x‖^2*candidate k h A B x)=A*ballMoment k h 1+B*ballMoment k h 2 := by
  have eq (x : Space k) : ‖x‖^2*candidate k h A B x=A*weight h 1 ‖x‖+B*weight h 2 ‖x‖ := by
    by_cases hx : ‖x‖<1 <;> norm_num [candidate,weight,hx,Real.rpow_two,Real.rpow_ofNat] <;> ring
  simp_rw [eq]
  rw [integral_add ((weight_integrable k hh (j:=1) (by positivity)).const_mul A)
    ((weight_integrable k hh (j:=2) (by positivity)).const_mul B),integral_const_mul,integral_const_mul]
  rfl

theorem candidate_mean_bound (k : ℕ) {h A B C m : ℝ} (hh : h<1) (an : 0≤A) (bn : 0≤B) (cp : 0<C)
    (mass : C*(A*ballMoment k h 0+B*ballMoment k h 1)=1)
    (moment : C*(A*ballMoment k h 1+B*ballMoment k h 2)=m) :
    ((k+2:ℝ)/2+2-h)*m≤(k+2:ℝ)/2+1 := by
  let a := (k+2:ℝ)/2
  let M := ballMoment k h
  have ap : 0<a := by dsimp [a];positivity
  have mpos : 0<M 1 := moment_positive k hh (by positivity)
  have e0 : (a+1-h)*M 1=a*M 0 := by simpa [a,M,sub_eq_add_neg,add_assoc] using moment_recurrence k (j:=0) hh (by positivity)
  have e1 : (a+2-h)*M 2=(a+1)*M 1 := by
    convert moment_recurrence k (j:=1) hh (by positivity) using 1 <;> dsimp [a,M] <;> ring
  have amh : a*M 1<a*M 0 := by nlinarith only [e0,mul_pos (sub_pos.mpr hh) mpos]
  have small := (mul_lt_mul_iff_right₀ ap).mp amh
  have bound : (a+2-h)*M 1≤(a+1)*M 0 := by linarith only [e0,small]
  change (a+2-h)*m≤a+1
  calc _ = C*(A*((a+2-h)*M 1)+B*((a+2-h)*M 2)) := by rw [←moment];dsimp [M];ring
       _ ≤ C*(A*((a+1)*M 0)+B*((a+1)*M 1)) := by rw [e1];gcongr
       _ = (a+1)*(C*(A*M 0+B*M 1)) := by ring
       _ = _ := by rw [mass,mul_one]

/-- The only candidate furnished by inversion of the ball potential cannot be
a nonnegative probability density with its own second moment in the intermediate range. -/
theorem ball_candidate_impossible (k : ℕ) {b C m : ℝ} (bl : lowerThreshold (k+2)<b) (bu : b<upperThreshold (k+2)) (cp : 0<C) :
    let d : ℝ := k+2
    let p := 2-b
    let h := (d-p)/2
    let B := d/(p*(1-h))
    let f := candidate k h (m-h*B) B
    ¬((∀ᵐ x ∂volume,0≤f x) ∧ IsProbabilityMeasure (densityLaw k (fun x => C*f x)) ∧
      (∫x : Space k,‖x‖^2 ∂densityLaw k (fun x => C*f x))=m) := by
  intro d p h B f hyp
  obtain ⟨nn,prob,mom⟩ := hyp
  have d2 : 2≤d := by dsimp [d];linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨pp,hhp,hh,bb⟩ := dimension_parameters d2 bl bu
  have pp : 0<p := pp
  have hh : h<1 := hh
  have hhp : 0<h := hhp
  have bp : 0<B := div_pos (by linarith) (mul_pos pp (sub_pos.mpr hh))
  have an : 0≤m-h*B := intercept_nonnegative nn
  have eq (g : Space k→ℝ) :
      (∫x,g x ∂densityLaw k (fun x => C*f x))=C*∫x,g x*f x := by
    unfold densityLaw
    have fm : Measurable f := candidate_measurable k h (m-h*B) B
    have cm : Measurable (fun x : Space k => ENNReal.ofReal (C*f x)) := (measurable_const.mul fm).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul cm
      (.of_forall fun _ => ENNReal.ofReal_lt_top) g,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [nn] with x hx
    rw [ENNReal.toReal_ofReal (mul_nonneg cp.le hx),smul_eq_mul]
    ring
  letI := prob
  have mass := eq (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,one_mul] at mass
  rw [eq] at mom
  rw [candidate_moment k hh] at mom
  rw [candidate_mass k hh] at mass
  have mean := candidate_mean_bound k hh an bp.le cp mass.symm mom
  have hi : (p+4)*m≤d+2 := by dsimp [d,p,h] at *; nlinarith only [mean]
  have lo : d*h≤(p*(1-h))*m := by
    have value : B*(p*(1-h))=d := div_mul_cancel₀ _ (mul_pos pp (sub_pos.mpr hh)).ne'
    nlinarith only [mul_nonneg an (mul_pos pp (sub_pos.mpr hh)).le,congrArg (fun x:ℝ => x*h) value]
  have into : d*h*(p+4)≤(d+2)*p*(1-h) := by
    nlinarith only [mul_le_mul_of_nonneg_right lo (by linarith : 0≤p+4),mul_le_mul_of_nonneg_right hi (mul_pos pp (sub_pos.mpr hh)).le]
  have thresh := (div_lt_iff₀ (by linarith : 0<d+1)).mp bl
  have pos := mul_pos (sub_pos.mpr bb) (by linarith only [thresh] : 0 < (d+1)*b+d^2-2*d-2)
  dsimp [h,p] at into
  nlinarith only [into,pos]
end QuarticAggregation
end
end

section
namespace QuarticAggregation
open Set MeasureTheory Real Metric Filter
open scoped ENNReal Topology
theorem cost_measurable (b : ℝ) : Measurable (cost b) := by
  have rm : Measurable (raw b) := by
    change Measurable (fun r : ℝ => r^4/4-(if b=0 then log r else r^b/b))
    by_cases bz : b=0
    · simp only [bz,if_true];exact ((measurable_id.pow_const 4).div_const 4).sub Real.measurable_log
    · simp only [if_neg bz];exact ((measurable_id.pow_const 4).div_const 4).sub ((measurable_id.pow measurable_const).div_const b)
  exact Measurable.ite ((measurableSet_singleton (0:ℝ)).inter (MeasurableSet.const (b≤0))) measurable_const (rm.sub measurable_const).ennreal_ofReal

theorem radial_raw_integrable (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) :
    IntegrableOn (fun x : Space k => raw b ‖x‖-raw b 1) (ball 0 3) := by
  let S : Set (Space k) := ball 0 3
  have deg : Module.finrank ℝ (Space k)=k+2 := by simp [Space]
  have finite : volume S≠⊤ := (measure_ball_lt_top ..).ne
  have constI (c : ℝ) : IntegrableOn (fun _ : Space k => c) S := integrableOn_const finite
  have powI (q : ℝ) (pq : -(k+2:ℝ)<q) : IntegrableOn (fun x : Space k => ‖x‖^q) S := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=-q) (by rw [deg];omega) (by rw [deg];push_cast;linarith)
    · exact .of_forall (fun x => by simp [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) q)])
    · exact (measurable_norm.pow measurable_const).aestronglyMeasurable
  have quartic : IntegrableOn (fun x : Space k => ‖x‖^4/4) S := by
    simpa only [IntegrableOn,Real.rpow_ofNat] using (powI 4 (by linarith [Nat.cast_nonneg (α:=ℝ) k])).div_const 4
  by_cases bz : b=0
  · subst b
    have rp := powI (-1) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have logI : IntegrableOn (fun x : Space k => log ‖x‖) S := by
      apply ((constI 3).add rp).mono'
      · exact (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Space k))] with x hx nz
        have n := norm_pos_iff.mpr nz
        have less : ‖x‖<3 := by simpa [S] using hx
        have up := Real.log_le_sub_one_of_pos n
        have low := Real.log_le_sub_one_of_pos (inv_pos.mpr n)
        rw [Real.log_inv] at low
        change ‖log ‖x‖‖≤3+‖x‖^(-(1:ℝ))
        rw [Real.norm_eq_abs,Real.rpow_neg_one,abs_le]
        constructor <;> linarith [inv_nonneg.mpr n.le]
    simpa [raw,S,Pi.sub_def] using (quartic.sub logI).sub (constI (raw 0 1))
  · simpa [raw,S,bz,Pi.sub_def] using (quartic.sub ((powI b bl).div_const b)).sub (constI (raw b 1))

theorem inner_cost_finite (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) :
    (∫⁻z : Space k in ball 0 3,cost b ‖z‖ ∂volume)<⊤ := by
  let S : Set (Space k) := ball 0 3
  have eq : (fun z : Space k => cost b ‖z‖) =ᵐ[volume.restrict S] fun z => ENNReal.ofReal (raw b ‖z‖-raw b 1) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Space k))] with z nz
    simp [cost,norm_ne_zero_iff.mpr nz]
  rw [lintegral_congr_ae eq]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt (radial_raw_integrable k bl).2

def uniformBall (k : ℕ) : Measure (Space k) :=
  ((volume : Measure (Space k)) (ball 0 1))⁻¹ • volume.restrict (ball 0 1)
theorem uniformBall_probability (k : ℕ) : IsProbabilityMeasure (uniformBall k) := by
  constructor
  simp [uniformBall,ENNReal.inv_mul_cancel (measure_ball_pos volume (0:Space k) zero_lt_one).ne' (measure_ball_lt_top ..).ne]

theorem uniformBall_energy_finite (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) :
    energy b (uniformBall k)<⊤ := by
  let S : Set (Space k) := ball 0 1
  let T : Set (Space k) := ball 0 3
  let c := ((volume : Measure (Space k)) S)⁻¹
  let K (z : Space k) := T.indicator (fun y => cost b ‖y‖) z
  have measK : Measurable K := ((cost_measurable b).comp measurable_norm).indicator measurableSet_ball
  have cf : c≠⊤ := ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ zero_lt_one).ne'
  let J := ∫⁻z : Space k,K z
  have jf : J<⊤ := by
    unfold J K
    rw [lintegral_indicator measurableSet_ball]
    exact inner_cost_finite k bl
  have bound (x : Space k) (hx : x∈S) : (∫⁻y in S,cost b (dist x y) ∂volume)≤J := by
    rw [←lintegral_indicator measurableSet_ball]
    calc _ ≤ ∫⁻y,K (x-y) := by
             apply lintegral_mono
             intro y
             by_cases hy : y∈S
             · have ax : ‖x‖<1 := by simpa [S] using hx
               have ay : ‖y‖<1 := by simpa [S] using hy
               have small : x-y∈T := by
                 have := norm_sub_le x y
                 simpa [T] using (by linarith : ‖x-y‖<3)
               have yy : y∈ball 0 (1:ℝ) := hy
               simp [K,yy,small,dist_eq_norm]
             · have yy : y∉ball 0 (1:ℝ) := hy
               simp [yy]
         _ = J := (volume.measurePreserving_sub_left x).lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding K
  have total : (∫⁻x in S,∫⁻y in S,cost b (dist x y) ∂volume ∂volume)≤J*volume S := by
    apply le_trans (lintegral_mono_ae (ae_restrict_mem measurableSet_ball |>.mono (fun x hx => bound x hx)))
    simp [S]
  unfold energy uniformBall
  change (∫⁻x,∫⁻y,cost b (dist x y) ∂c • volume.restrict S ∂c • volume.restrict S)<⊤
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' c _ cf]
  apply ENNReal.mul_lt_top cf.lt_top
  apply ENNReal.mul_lt_top cf.lt_top
  exact total.trans_lt (ENNReal.mul_lt_top jf (measure_ball_lt_top ..))

theorem minimizer_finite_energy (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) {μ : Measure (Space k)} (hm : minimizes b μ) :
    energy b μ<⊤ := (hm.2 _ (uniformBall_probability k)).trans_lt (uniformBall_energy_finite k bl)
theorem singular_minimizer_atomless (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) (bb : b≤0)
    {μ : Measure (Space k)} (hm : minimizes b μ) (x : Space k) : μ {x}=0 := by
  by_contra ne
  exact (minimizer_finite_energy k bl hm).ne (atom_forces_infinite bb μ x ne)
end QuarticAggregation
end

section
namespace QuarticAggregation
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
def repulsion (b r : ℝ) := if b=0 then log r else r^b/b
def separation {k : ℕ} (z : Space k × Space k) := dist z.1 z.2
def dilation {k : ℕ} (μ : Measure (Space k)) (t : ℝ) := μ.map (fun x => t • x)
theorem separation_nonnegative {k : ℕ} (z : Space k × Space k) : 0≤separation z := dist_nonneg
theorem separation_measurable (k : ℕ) : Measurable (@separation k) := measurable_fst.dist measurable_snd
theorem dilation_probability {k : ℕ} (μ : Measure (Space k)) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (dilation μ t) := by
  constructor
  rw [dilation,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem pair_energy_eq {k : ℕ} (b : ℝ) (μ : Measure (Space k)) [SFinite μ] :
    energy b μ=∫⁻z,cost b (separation z) ∂μ.prod μ :=
  (lintegral_prod _ ((cost_measurable b).comp (separation_measurable k)).aemeasurable).symm

theorem dilation_energy {k : ℕ} (b : ℝ) (μ : Measure (Space k)) [IsProbabilityMeasure μ] {t : ℝ} (tp : 0<t) :
    energy b (dilation μ t)=∫⁻z,cost b (t*separation z) ∂μ.prod μ := by
  letI := dilation_probability μ t
  rw [pair_energy_eq,dilation,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    lintegral_map (f:=fun z : Space k×Space k => cost b (separation z)) ((cost_measurable b).comp (separation_measurable k)) (by fun_prop)]
  apply lintegral_congr
  intro z
  simp [separation,dist_smul₀,abs_of_pos tp]

theorem pair_regular {k : ℕ} {b : ℝ} {μ : Measure (Space k)} [IsProbabilityMeasure μ] (en : energy b μ<⊤) :
    ∀ᵐ z ∂μ.prod μ,separation z≠0 ∨ 0<b := by
  rw [pair_energy_eq] at en
  filter_upwards [ae_lt_top ((cost_measurable b).comp (separation_measurable k)) en.ne] with z hz
  change cost b (separation z)<⊤ at hz
  by_contra! h
  rw [h.1,cost_zero_infinite h.2] at hz
  exact hz.false

theorem finite_pair_moments {k : ℕ} {b : ℝ} (bl : b<4) {μ : Measure (Space k)} [IsProbabilityMeasure μ]
    (en : energy b μ<⊤) :
    Integrable (fun z => (separation z)^4) (μ.prod μ) ∧ Integrable (fun z => repulsion b (separation z)) (μ.prod μ) := by
  let τ := μ.prod μ
  have reg := pair_regular en
  rw [pair_energy_eq] at en
  have ci : Integrable (fun z => (cost b (separation z)).toReal) τ :=
    integrable_toReal_of_lintegral_ne_top ((cost_measurable b).comp (separation_measurable k)).aemeasurable en.ne
  obtain ⟨C,hC⟩ := cost_coercive bl
  have fourth : Integrable (fun z => separation z^4) τ := by
    apply ((integrable_const C).add (ci.const_mul 8)).mono'
    · exact ((separation_measurable k).pow_const 4).aestronglyMeasurable
    · exact .of_forall (fun z => by simpa [Real.norm_of_nonneg (pow_nonneg (separation_nonnegative z) 4)] using hC _ (separation_nonnegative z))
  refine ⟨fourth,((fourth.div_const 4).sub (ci.add (integrable_const (raw b 1)))).congr ?_⟩
  filter_upwards [reg] with z hz
  change separation z^4/4-((cost b (separation z)).toReal+raw b 1)=repulsion b (separation z)
  rw [cost_real_eq bl (separation_nonnegative z) hz]
  unfold repulsion raw
  ring

def scaleValue (b A B t : ℝ) := t^4*A/4-(if b=0 then log t+B else t^b*B)-raw b 1
theorem scale_energy_formula {k : ℕ} {b : ℝ} (bl : b<4) {μ : Measure (Space k)} [IsProbabilityMeasure μ]
    (en : energy b μ<⊤) {t : ℝ} (tp : 0<t) :
    let τ := μ.prod μ
    let A := ∫z,(separation z)^4 ∂τ
    let B := ∫z,repulsion b (separation z) ∂τ
    energy b (dilation μ t)=ENNReal.ofReal (scaleValue b A B t) ∧ 0≤scaleValue b A B t := by
  intro τ A B
  obtain ⟨qi,ri⟩ := finite_pair_moments bl en
  let Q (z : Space k × Space k) := (t^4/4)*separation z^4
  let R (z : Space k × Space k) := if b=0 then log t+repulsion b (separation z) else t^b*repulsion b (separation z)
  have qInt : Integrable Q τ := qi.const_mul _
  have rInt : Integrable R τ := by
    by_cases bz : b=0
    · simpa [R,bz] using (integrable_const (log t)).add ri
    · simpa [R,bz] using ri.const_mul (t^b)
  have pteq : ∀ᵐ z ∂τ,cost b (t*separation z)=ENNReal.ofReal (Q z-R z-raw b 1) ∧ 0≤Q z-R z-raw b 1 := by
    filter_upwards [pair_regular en] with z hz
    have reg : t*separation z≠0 ∨ 0<b := hz.imp_left (mul_ne_zero tp.ne')
    have rn := mul_nonneg tp.le (separation_nonnegative z)
    have eq : raw b (t*separation z)=Q z-R z := by
      by_cases bz : b=0
      · have nz := hz.resolve_right (by simp [bz])
        simp [raw,repulsion,Q,R,bz,mul_pow,log_mul tp.ne' nz];ring
      · simp [raw,repulsion,Q,R,bz,mul_pow,mul_rpow tp.le (separation_nonnegative z)];ring
    have ok := cost_real_eq bl rn reg
    rw [eq] at ok
    refine ⟨?_,ok ▸ ENNReal.toReal_nonneg⟩
    rw [cost,if_neg (by rcases reg with h|h <;> simp [*]),eq]
  have q : (∫z,Q z ∂τ)=(t^4/4)*A := integral_const_mul _ _
  have rr : (∫z,R z ∂τ)=if b=0 then log t+B else t^b*B := by
    by_cases bz : b=0
    · simp only [R,if_pos bz,B]
      rw [integral_add (μ:=τ) (integrable_const (log t)) (show Integrable (fun z => repulsion b (separation z)) τ from ri),integral_const,probReal_univ,one_smul]
    · simp only [R,if_neg bz,integral_const_mul,B]
  have eq : (∫z,Q z-R z-raw b 1 ∂τ)=scaleValue b A B t := by
    have diff : Integrable (fun z => Q z-R z) τ := qInt.sub rInt
    rw [integral_sub diff (integrable_const _),integral_sub qInt rInt,q,rr]
    simp only [scaleValue,integral_const,probReal_univ,one_smul]
    ring
  refine ⟨?_,eq ▸ integral_nonneg_of_ae (pteq.mono (fun _ h => h.2))⟩
  have diff2 : Integrable (fun z => Q z-R z-raw b 1) τ := (qInt.sub rInt).sub (integrable_const _)
  rw [dilation_energy b μ tp,lintegral_congr_ae (pteq.mono (fun _ h => h.1)),
    ←ofReal_integral_eq_lintegral_ofReal diff2 (pteq.mono (fun _ h => h.2)),eq]
end QuarticAggregation
end

section
namespace QuarticAggregation
open Set Real MeasureTheory Filter
open scoped Topology ENNReal

theorem scale_derivative (b A B : ℝ) :
    HasDerivAt (scaleValue b A B) (A-(if b=0 then 1 else b*B)) 1 := by
  have q := (((hasDerivAt_pow 4 (1:ℝ)).mul_const A).div_const 4)
  by_cases bz : b=0
  · subst b
    have eq : scaleValue 0 A B = ((fun t : ℝ => t^4*A/4)-(fun t => log t+B))-(fun _ => raw 0 1) :=
      funext (fun x => by simp [scaleValue])
    rw [eq]
    simpa [Pi.sub_def] using (q.sub ((Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)).add_const B)).sub_const (raw 0 1)
  · have eq : scaleValue b A B = ((fun t : ℝ => t^4*A/4)-(fun t => t^b*B))-(fun _ => raw b 1) :=
      funext (fun x => by simp [scaleValue,bz])
    rw [eq]
    simpa [bz,Pi.sub_def] using (q.sub ((Real.hasDerivAt_rpow_const (x:=1) (p:=b) (Or.inl one_ne_zero)).mul_const B)).sub_const (raw b 1)

/-- Every minimizing probability for the actual pair-interaction energy
satisfies the dilation (virial) identity, including the logarithmic case. -/
theorem minimizer_pair_moment_identity (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) (bu : b<4)
    {μ : Measure (Space k)} (hm : minimizes b μ) :
    (∫z,(separation z)^4 ∂μ.prod μ)=∫z,(separation z)^b ∂μ.prod μ := by
  letI := hm.1
  have en := minimizer_finite_energy k bl hm
  let τ := μ.prod μ
  let A := ∫z,separation z^4 ∂τ
  let B := ∫z,repulsion b (separation z) ∂τ
  have atOne := scale_energy_formula bu en (t:=1) zero_lt_one
  have id : dilation μ 1=μ := by simp [dilation]
  rw [id] at atOne
  have loc : IsLocalMin (scaleValue b A B) 1 := by
    apply Filter.Eventually.mono (Ioi_mem_nhds zero_lt_one)
    intro t tp
    have hyp := hm.2 _ (dilation_probability μ t)
    have test := scale_energy_formula bu en tp
    rw [atOne.1,test.1] at hyp
    exact (ENNReal.ofReal_le_ofReal_iff test.2).mp hyp
  have eq := loc.deriv_eq_zero
  rw [(scale_derivative b A B).deriv] at eq
  by_cases bz : b=0
  · simp [bz,A,τ] at eq ⊢
    linarith
  · rw [if_neg bz,sub_eq_zero] at eq
    change A=_
    rw [eq]
    change b*(∫z,repulsion b (separation z) ∂τ)=_
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun z => by simp [repulsion,bz];field_simp)

/-- The singular-repulsion part of the intermediate phase has no point atoms
anywhere, and every minimizer obeys the quartic/repulsive moment identity. -/
theorem transition_minimizer_necessary (k : ℕ) {b : ℝ} (bl : lowerThreshold (k+2)<b) (bu : b<upperThreshold (k+2))
    {μ : Measure (Space k)} (hm : minimizes b μ) :
    energy b μ<⊤ ∧ (∫z,(separation z)^4 ∂μ.prod μ)=∫z,(separation z)^b ∂μ.prod μ ∧
    (b≤0 → ∀x,μ {x}=0) := by
  have d := dimension_parameters (d:=(k+2:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) bl bu
  have lo : -(k+2:ℝ)<b := by linarith only [d.2.1]
  exact ⟨minimizer_finite_energy k lo hm,minimizer_pair_moment_identity k lo d.2.2.2 hm,
    fun h x => singular_minimizer_atomless k lo h hm x⟩
end QuarticAggregation
end
