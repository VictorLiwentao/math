module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section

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
