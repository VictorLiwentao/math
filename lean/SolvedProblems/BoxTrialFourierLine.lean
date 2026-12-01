module

public import SolvedProblems.BoxTrialInterval
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
namespace BoxTrial
open Polynomial Set Filter Topology MeasureTheory Real BoxFaceMagnitude
open scoped FourierTransform

theorem tail_deriv {j : ℕ} (h : j<3) (x : ℝ) : HasDerivAt (tail j) (tail (j+1) x) x := by
  interval_cases j
  exacts [profile_deriv x,first_deriv x,second_deriv x]

theorem tail_limit (j : ℕ) : Tendsto (tail j) atTop (𝓝 0) := by
  have h (p : ℝ[X]) : Tendsto (fun x : ℝ=>p.eval x*exp (-x)) atTop (𝓝 0) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add,add_mul,zero_add] using hp.add hq
    | monomial n c => simpa [mul_assoc] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul c
  simpa [funext (tail_eq j)] using h (tailPoly j)

theorem plateau_continuous {a b : ℝ} (h : a≤b) {j : ℕ} (hj : j<3) : Continuous (plateau a b j) := by
  have ec : tail j 0 = if j=0 then 1 else 0 := by interval_cases j <;> norm_num [tail,profile,first,second]
  have ef : (-1:ℝ)^j*tail j 0=if j=0 then 1 else 0 := by rw [ec];split_ifs with k <;> simp [*]
  unfold plateau glue
  apply Continuous.if
  · intro x hx
    change x∈frontier (Iio a) at hx
    simp only [frontier_Iio,mem_singleton_iff] at hx
    subst x;simp [not_lt.mpr h,ef]
  · exact continuous_const.mul ((tail_cont j).comp (continuous_const.sub continuous_id))
  · apply Continuous.if
    · intro x hx
      change x∈frontier (Ioi b) at hx
      simp only [frontier_Ioi,mem_singleton_iff] at hx
      subst x;simp [ec]
    · exact (tail_cont j).comp (continuous_id.sub continuous_const)
    · exact continuous_const

theorem plateau_deriv_off {a b : ℝ} (hab : a≤b) {j : ℕ} (hj : j<3) {x : ℝ} (ha : x≠a) (hb : x≠b) :
    HasDerivAt (plateau a b j) (plateau a b (j+1) x) x := by
  have en (z : ℝ) : (if j+1=0 then (1:ℝ) else 0)=0 := by simp
  by_cases l : x<a
  · have h:=((tail_deriv hj (a-x)).comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))).const_mul ((-1:ℝ)^j)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [gt_mem_nhds l] with y hy;simp [plateau,glue,hy,Function.comp_def]
    · simp [plateau,glue,l,pow_succ]
  · have al : a<x := lt_of_le_of_ne (le_of_not_gt l) (Ne.symm ha)
    by_cases r : b<x
    · have h:=(tail_deriv hj (x-b)).comp x ((hasDerivAt_id x).sub (hasDerivAt_const x b))
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds al,lt_mem_nhds r] with y hy hz;simp [plateau,glue,not_lt.mpr hy.le,hz,Function.comp_def]
      · simp [plateau,glue,l,r]
    · have rb : x<b := lt_of_le_of_ne (le_of_not_gt r) hb
      refine ((hasDerivAt_const x (if j=0 then (1:ℝ) else 0)).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds al,gt_mem_nhds rb] with y hy hz;simp [plateau,glue,not_lt.mpr hy.le,not_lt.mpr hz.le]
      · simp [plateau,glue,l,r]

theorem plateaulimits {a b : ℝ} (hab : a≤b) (j : ℕ) :
    Tendsto (plateau a b j) atBot (𝓝 0) ∧ Tendsto (plateau a b j) atTop (𝓝 0) := by
  constructor
  · have lim:=(tail_limit j).comp (show Tendsto (fun x:ℝ=>a-x) atBot atTop by simpa [sub_eq_add_neg,add_comm] using tendsto_atTop_add_const_right atBot a tendsto_neg_atBot_atTop)
    have h:=lim.const_mul ((-1:ℝ)^j)
    simp only [mul_zero] at h
    apply h.congr';filter_upwards [eventually_lt_atBot a] with x hx;simp [plateau,glue,hx,Function.comp_def]
  · have lim:=(tail_limit j).comp (tendsto_atTop_add_const_right atTop (-b) tendsto_id)
    apply lim.congr';filter_upwards [eventually_gt_atTop b] with x hx
    simp [plateau,glue,not_lt.mpr (hab.trans hx.le),hx,Function.comp_def,sub_eq_add_neg]

theorem fundamental_split {a b : ℝ} (hab : a≤b) {f g : ℝ→ℂ} (c : Continuous f)
    (d : ∀ x,x≠a→x≠b→HasDerivAt f (g x) x) (hg : Integrable g)
    (l : Tendsto f atBot (𝓝 0)) (r : Tendsto f atTop (𝓝 0)) : (∫ x,g x)=0 := by
  have left:=integral_Iic_of_hasDerivAt_of_tendsto (a:=a) c.continuousAt.continuousWithinAt
    (fun x hx=>d x hx.ne (hx.trans_le hab).ne) hg.integrableOn l
  have right:=integral_Ioi_of_hasDerivAt_of_tendsto (a:=b) c.continuousAt.continuousWithinAt
    (fun x hx=>d x (hab.trans_lt hx).ne' hx.ne') hg.integrableOn r
  have mid:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab c.continuousOn
    (fun x hx=>d x hx.1.ne' hx.2.ne) hg.intervalIntegrable
  have span:=intervalIntegral.integral_Iic_sub_Iic (a:=a) (b:=b) hg.integrableOn hg.integrableOn
  have whole:=intervalIntegral.integral_Iic_add_Ioi (b:=b) hg.integrableOn hg.integrableOn
  rw [←span] at mid
  rw [←whole]
  linear_combination left + right + mid

def multiplier (u : ℝ) : ℂ := ((1+1)*π*u:ℝ)*Complex.I
def phase (u x : ℝ) := Complex.exp (-multiplier u*(x:ℂ))

theorem phase_cont (u : ℝ) : Continuous (phase u) := by unfold phase;fun_prop

theorem phase_unit (u x : ℝ) : ‖phase u x‖=1 := by
  simp [phase,multiplier,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem phase_deriv (u x : ℝ) : HasDerivAt (phase u) (-multiplier u*phase u x) x := by
  have h:=(((hasDerivAt_id x).ofReal_comp).const_mul (-multiplier u)).cexp
  exact h.congr_deriv (by simp [phase,mul_comm])

theorem line_fourier (u : ℝ) (f : ℝ→ℝ) :
    𝓕 (fun x=>(f x:ℂ)) u=∫ x,phase u x*(f x:ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul];congr 1;funext x
  unfold phase multiplier
  congr 1;congr 1;push_cast;ring

theorem wave_integrable (u : ℝ) {f : ℝ→ℝ} (hi : Integrable f) :
    Integrable (fun x=>phase u x*(f x:ℂ)) := by
  apply (integrable_norm_iff ((phase_cont u).aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable))).mp
  simpa [norm_mul,phase_unit] using hi.norm

theorem plateau_fourier_succ {a b : ℝ} (hab : a≤b) {j : ℕ} (hj : j<3) (u : ℝ) :
    𝓕 (fun x=>(plateau a b (j+1) x:ℂ)) u=multiplier u*𝓕 (fun x=>(plateau a b j x:ℂ)) u := by
  let wave (n : ℕ) (x : ℝ) := phase u x*(plateau a b n x:ℂ)
  have hi (n : ℕ) : Integrable (wave n) := wave_integrable u (plateau_integrable hab n)
  have c : Continuous (wave j) := (phase_cont u).mul (Complex.continuous_ofReal.comp (plateau_continuous hab hj))
  have lim {l : Filter ℝ} (hl : Tendsto (plateau a b j) l (𝓝 0)) : Tendsto (wave j) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hl ⊢
    simpa [wave,norm_mul,phase_unit] using hl
  have d (x : ℝ) (ha : x≠a) (hb : x≠b) : HasDerivAt (wave j) (wave (j+1) x - multiplier u * wave j x) x := by
    convert (phase_deriv u x).mul (plateau_deriv_off hab hj ha hb).ofReal_comp using 1
    unfold wave;ring
  have H:=fundamental_split hab c d ((hi (j+1)).sub ((hi j).const_mul _))
    (lim (plateaulimits hab j).1) (lim (plateaulimits hab j).2)
  rw [integral_sub (hi (j+1)) ((hi j).const_mul _),integral_const_mul] at H
  simp_rw [line_fourier]
  exact sub_eq_zero.mp H

theorem plateau_fourier {a b : ℝ} (hab : a≤b) {j : ℕ} (hj : j≤3) (u : ℝ) :
    𝓕 (fun x=>(plateau a b j x:ℂ)) u=multiplier u^j*𝓕 (fun x=>(plateau a b 0 x:ℂ)) u := by
  induction j with
  | zero => simp
  | succ j ih => rw [plateau_fourier_succ hab (by omega),ih (by omega),pow_succ];ring

end BoxTrial
