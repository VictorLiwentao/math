module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section

section
namespace BoxFaceMagnitude
open Real Filter Topology MeasureTheory Set

def cost (u v w z : ℝ) := u^2+3*v^2+3*w^2+z^2
def defect (u v w z : ℝ) := u+3*v+3*w+z
def boundary (u v w : ℝ) := 3*u^2+6*u*v+2*u*w+8*v^2+6*v*w+3*w^2

theorem boundary_derivative {u v w : ℝ→ℝ} {x z : ℝ} (du : HasDerivAt u (v x) x)
    (dv : HasDerivAt v (w x) x) (dw : HasDerivAt w z x) :
    HasDerivAt (fun s => boundary (u s) (v s) (w s))
      (defect (u x) (v x) (w x) z ^2 - cost (u x) (v x) (w x) z) x := by
  have H := ((((((du.pow 2).const_mul 3).add ((du.mul dv).const_mul 6)).add
    ((du.mul dw).const_mul 2)).add ((dv.pow 2).const_mul 8)).add ((dv.mul dw).const_mul 6)).add
    ((dw.pow 2).const_mul 3)
  convert H using 1 <;> first | (funext x; dsimp [boundary]; ring) | (dsimp [defect,cost]; ring)

theorem boundary_zero {u v w : ℝ→ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun x => boundary (u x) (v x) (w x)) atTop (𝓝 0) := by
  unfold boundary
  convert ((((((hu.pow 2).const_mul 3).add ((hu.mul hv).const_mul 6)).add
    ((hu.mul hw).const_mul 2)).add ((hv.pow 2).const_mul 8)).add ((hv.mul hw).const_mul 6)).add
    ((hw.pow 2).const_mul 3) using 1 <;> first | (funext x; ring) | norm_num

theorem half_line_lower {u v w z : ℝ→ℝ} (du : ∀ x,HasDerivAt u (v x) x)
    (dv : ∀ x,HasDerivAt v (w x) x) (dw : ∀ x,HasDerivAt w (z x) x)
    (zcont : Continuous z) (h₀ : u 0=1) (h₁ : v 0=0) (h₂ : w 0=0)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (finiteEnergy : IntegrableOn (fun x => cost (u x) (v x) (w x) (z x)) (Ioi 0)) :
    3 ≤ ∫ x in Ioi (0:ℝ), cost (u x) (v x) (w x) (z x) := by
  have uc : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have vc : Continuous v := continuous_iff_continuousAt.mpr fun x => (dv x).continuousAt
  have wc : Continuous w := continuous_iff_continuousAt.mpr fun x => (dw x).continuousAt
  have ic : IntegrableOn (fun x => (defect (u x) (v x) (w x) (z x))^2) (Ioi 0) := by
    apply (finiteEnergy.const_mul 16).mono'
    · have c : Continuous (fun x => (defect (u x) (v x) (w x) (z x))^2) := by unfold defect; fun_prop
      exact c.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      unfold defect cost
      nlinarith [sq_nonneg (u x-v x),sq_nonneg (u x-w x),sq_nonneg (u x-z x),sq_nonneg (v x-w x),
        sq_nonneg (v x-z x),sq_nonneg (w x-z x),sq_nonneg (u x),sq_nonneg (v x),sq_nonneg (w x),sq_nonneg (z x)]
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun x _ => boundary_derivative (du x) (dv x) (dw x)) (ic.sub finiteEnergy) (boundary_zero hu hv hw)
  rw [integral_sub ic finiteEnergy,h₀,h₁,h₂] at eq
  norm_num [boundary] at eq
  linarith only [eq,integral_nonneg (μ:=volume.restrict (Ioi 0)) (fun x => sq_nonneg (defect (u x) (v x) (w x) (z x)))]

def profile (x : ℝ) := (1+x+x^2/2)*exp (-x)
def first (x : ℝ) := -(x^2/2)*exp (-x)
def second (x : ℝ) := (x^2/2-x)*exp (-x)
def third (x : ℝ) := (-x^2/2+2*x-1)*exp (-x)
theorem profile_deriv (x : ℝ) : HasDerivAt profile (first x) x := by
  have H := (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).add (((hasDerivAt_id x).pow 2).div_const 2)).mul
    (Real.hasDerivAt_exp (-x) |>.comp x (hasDerivAt_id x).neg)
  convert H using 1 <;> first | (funext s; rfl) | (simp [first,Function.comp_def]; ring)
theorem first_deriv (x : ℝ) : HasDerivAt first (second x) x := by
  have H := ((((hasDerivAt_id x).pow 2).div_const 2).neg).mul
    (Real.hasDerivAt_exp (-x) |>.comp x (hasDerivAt_id x).neg)
  convert H using 1 <;> first | (funext s; rfl) | (simp [second,Function.comp_def]; ring)
theorem second_deriv (x : ℝ) : HasDerivAt second (third x) x := by
  have H := ((((hasDerivAt_id x).pow 2).div_const 2).sub (hasDerivAt_id x)).mul
    (Real.hasDerivAt_exp (-x) |>.comp x (hasDerivAt_id x).neg)
  convert H using 1 <;> first | (funext s; rfl) | (simp [third,Function.comp_def]; ring)

theorem profile_energy : (∫ x in Ioi (0:ℝ),cost (profile x) (first x) (second x) (third x))=3 := by
  let f (x : ℝ) := -boundary (profile x) (first x) (second x)
  have h (x : ℝ) : HasDerivAt f (cost (profile x) (first x) (second x) (third x)) x := by
    have d : defect (profile x) (first x) (second x) (third x)=0 := by unfold defect profile first second third; ring
    simpa [f,d,Pi.neg_def] using (boundary_derivative (profile_deriv x) (first_deriv x) (second_deriv x)).neg
  have H₀ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have H₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have H₂ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  simp only [pow_zero,one_mul] at H₀
  simp only [pow_one] at H₁
  have hu : Tendsto profile atTop (𝓝 0) := by convert (H₀.add H₁).add (H₂.div_const 2) using 1 <;> first | (funext x; unfold profile; ring) | norm_num
  have hv : Tendsto first atTop (𝓝 0) := by convert (H₂.div_const 2).neg using 1 <;> first | (funext x; unfold first; ring) | norm_num
  have hw : Tendsto second atTop (𝓝 0) := by convert (H₂.div_const 2).sub H₁ using 1 <;> first | (funext x; unfold second; ring) | norm_num
  have hf : Tendsto f atTop (𝓝 0) := by simpa [f] using (boundary_zero hu hv hw).neg
  have eq := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun x _ => h x)
    (fun x _ => by unfold cost; positivity) hf
  simpa [f,boundary,profile,first,second] using eq

theorem cut_defect {cube joined face : ℝ→ℝ}
    (hc : Tendsto (fun t => (64*π^2*cube t-t^5)/t^4) atTop (𝓝 30))
    (hj : Tendsto (fun t => (64*π^2*joined t-2*t^5)/t^4) atTop (𝓝 54))
    (hf : Tendsto (fun t => face t/t^4) atTop (𝓝 (1/(12*π^2)))) :
    Tendsto (fun t => (joined t+face t-cube t-cube t)/t^4) atTop (𝓝 (-(1/(96*π^2)))) := by
  have H := ((hj.sub (hc.const_mul 2)).div_const (64*π^2)).add hf
  have pi0 := Real.pi_pos.ne'
  convert H.congr' _ using 1
  · field_simp [pi0]; ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne',pi0]; ring

end BoxFaceMagnitude
end

section
namespace BoxTrial
open MeasureTheory Real Set Filter Topology BoxFaceMagnitude
open Polynomial

/-- The ordinary derivatives on an exterior ray, in increasing order. -/
def tail : ℕ → ℝ → ℝ
  | 0 => profile
  | 1 => first
  | 2 => second
  | 3 => third
  | _ + 4 => 0

def tailPoly : ℕ → ℝ[X]
  | 0 => 1 + X + C (1/2) * X^2
  | 1 => C (-1/2) * X^2
  | 2 => C (1/2) * X^2 - X
  | 3 => C (-1/2) * X^2 + C 2 * X - 1
  | _ + 4 => 0

theorem tail_eq (j : ℕ) (x : ℝ) : tail j x = (tailPoly j).eval x * exp (-x) := by
  rcases j with _|_|_|_|j <;> simp [tail,tailPoly,profile,first,second,third] <;> ring

theorem tail_cont (j : ℕ) : Continuous (tail j) := by
  simp_rw [funext (tail_eq j)];fun_prop

theorem polynomial_exp_integrable (P : ℝ[X]) {c : ℝ} (hc : 0<c) :
    IntegrableOn (fun x : ℝ => P.eval x * exp (-c*x)) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [eval_add,add_mul];exact (show Integrable _ _ from hp).fun_add hq
  | monomial n r =>
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1) (by exact_mod_cast (show (-1:ℤ)<(n:ℤ) by omega) : -1<(n:ℝ)) zero_lt_one hc
    simpa [mul_assoc,IntegrableOn] using h.const_mul r

theorem tail_integrable (j : ℕ) : IntegrableOn (tail j) (Ioi 0) := by
  simpa [funext (tail_eq j)] using polynomial_exp_integrable (tailPoly j) zero_lt_one

theorem tail_square_integrable (j : ℕ) : IntegrableOn (fun x => (tail j x)^2) (Ioi 0) := by
  have h:=polynomial_exp_integrable ((tailPoly j)^2) (by norm_num : (0:ℝ)<2)
  convert h using 1
  funext x
  rw [tail_eq,mul_pow,←exp_nat_mul,eval_pow]
  congr 2 <;> push_cast <;> ring

def tailEnergy (j : ℕ) := ∫ x in Ioi (0:ℝ), (tail j x)^2

theorem total_tail_energy : ∑ j∈Finset.range 4,((3:ℕ).choose j:ℝ)*tailEnergy j=3 := by
  have hi (j : ℕ) := tail_square_integrable j
  have eq:= profile_energy
  unfold cost at eq
  change (∫ x in Ioi (0:ℝ),tail 0 x^2+3*tail 1 x^2+3*tail 2 x^2+tail 3 x^2)=3 at eq
  rw [integral_add (((hi 0).fun_add ((hi 1).const_mul 3)).fun_add ((hi 2).const_mul 3)) (hi 3),
    integral_add ((hi 0).fun_add ((hi 1).const_mul 3)) ((hi 2).const_mul 3),
    integral_add (hi 0) ((hi 1).const_mul 3),integral_const_mul,integral_const_mul] at eq
  simpa [Finset.sum_range_succ,tailEnergy] using eq

/-- A constant on the interval glued to independent left and right exterior fields. -/
def glue (a b : ℝ) (f g : ℝ→ℝ) (c x : ℝ) :=
  if x<a then f (a-x) else if b<x then g (x-b) else c

theorem glue_integral {a b : ℝ} (hab : a≤b) {f g : ℝ→ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (c : ℝ) :
    Integrable (glue a b f g c) ∧
    (∫ x,glue a b f g c x)=(∫ x in Ioi 0,f x)+(∫ x in Ioi 0,g x)+(b-a)*c := by
  let F:ℝ→ℝ:=(Ioi 0).indicator f
  let G:ℝ→ℝ:=(Ioi 0).indicator g
  let H:ℝ→ℝ:=(Icc a b).indicator (fun _=>c)
  have form : glue a b f g c = (fun x=>F (a-x)+G (x-b)+H x) := by
    funext x
    by_cases l : x<a
    · simp [glue,F,G,H,l,not_lt.mpr (l.le.trans hab),Set.indicator_of_mem,sub_pos.mpr l,
        not_lt.mpr l.le,not_lt.mpr (l.le.trans hab),not_le.mpr l]
    · by_cases r : b<x
      · simp [glue,F,G,H,l,r,sub_pos.mpr r,not_le.mpr r]
      · simp [glue,F,G,H,l,r,le_of_not_gt l,le_of_not_gt r]
  have il : Integrable F := hf.integrable_indicator measurableSet_Ioi
  have ir : Integrable G := hg.integrable_indicator measurableSet_Ioi
  have im : Integrable H := (integrableOn_const (hs:=measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have il' : Integrable (fun x=>F (a-x)) := il.comp_sub_left a
  have ir' : Integrable (fun x=>G (x-b)) := ir.comp_sub_right b
  rw [form]
  refine ⟨(il'.fun_add ir').add im,?_⟩
  rw [integral_add (il'.fun_add ir') im,integral_add il' ir',integral_sub_left_eq_self,integral_sub_right_eq_self]
  simp [F,G,H,integral_indicator,measurableSet_Ioi,measurableSet_Icc,Real.volume_real_Icc_of_le hab]

/-- The plateau trial and its weak derivatives. Odd derivatives change sign on the left ray. -/
def plateau (a b : ℝ) (j : ℕ) :=
  glue a b (fun x=>(-1:ℝ)^j*tail j x) (tail j) (if j=0 then 1 else 0)

theorem plateau_integrable {a b : ℝ} (h : a≤b) (j : ℕ) : Integrable (plateau a b j) :=
  (glue_integral h ((tail_integrable j).const_mul _) (tail_integrable j) _).1

theorem plateau_square {a b : ℝ} (h : a≤b) (j : ℕ) :
    Integrable (fun x=>plateau a b j x^2) ∧
    (∫ x,plateau a b j x^2)=(if j=0 then b-a else 0)+2*tailEnergy j := by
  have form : (fun x=>plateau a b j x^2) = glue a b (fun x=>tail j x^2) (fun x=>tail j x^2) (if j=0 then 1 else 0) := by
    funext x
    unfold plateau glue
    have sign : ((-1:ℝ)^j)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    split_ifs <;> simp [mul_pow,sign]
  rw [form]
  obtain ⟨hi,eq⟩:=glue_integral h (tail_square_integrable j) (tail_square_integrable j) (if j=0 then 1 else 0)
  refine ⟨hi,?_⟩
  rw [eq];split_ifs <;> unfold tailEnergy <;> ring
end BoxTrial
end

section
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
end

section
namespace BoxTrial
open Finset Filter

abbrev Axis := Fin 5

def multiplicity {j : ℕ} (w : Fin j→Axis) (k : Axis) := (univ.filter (fun r=>w r=k)).card

/-- The ordered derivative word contributes on a stratum only if every differentiating
coordinate belongs to its exterior axes. -/
def coefficient (a : ℕ→ℝ) (l : Axis→ℝ) (s : Finset Axis) :=
  ∑ j∈range 4,((3:ℕ).choose j:ℝ)*∑ w : Fin j→Axis,
    if ∀ r,w r∈s then (∏ k∈s,2*a (multiplicity w k))*(∏ k∈sᶜ,l k) else 0

def expansion (a : ℕ→ℝ) (l : Axis→ℝ) (t : ℝ) :=
  ∑ j∈range 4,((3:ℕ).choose j:ℝ)*∑ w : Fin j→Axis,
    ∏ k, ((if multiplicity w k=0 then t*l k else 0)+2*a (multiplicity w k))

theorem word_expansion (a : ℕ→ℝ) (l : Axis→ℝ) (t : ℝ) {j : ℕ} (w : Fin j→Axis) :
    (∏ k,((if multiplicity w k=0 then t*l k else 0)+2*a (multiplicity w k)))=
    ∑ s : Finset Axis, t^(5-s.card) * (if ∀ r,w r∈s then
      (∏ k∈s,2*a (multiplicity w k))*(∏ k∈sᶜ,l k) else 0) := by
  classical
  simp_rw [add_comm (ite _ _ _),Fintype.prod_add]
  apply sum_congr rfl
  intro s _
  have countZero (k : Axis) : multiplicity w k=0 ↔ ∀ r,w r≠k := by simp [multiplicity]
  by_cases hw : ∀ r,w r∈s
  · rw [if_pos hw]
    have eq : (∏ k∈sᶜ, if multiplicity w k=0 then t*l k else 0)=∏ k∈sᶜ,t*l k := by
      apply prod_congr rfl;intro k hk
      rw [if_pos ((countZero k).mpr (fun r e=>mem_compl.mp hk (e ▸ hw r)))]
    rw [eq,prod_mul_distrib (f:=fun _=>t) (g:=l),prod_const,card_compl]
    simp [Fintype.card_fin];ring
  · rw [if_neg hw,mul_zero]
    obtain ⟨r,hr⟩:=not_forall.mp hw
    rw [prod_eq_zero (mem_compl.mpr hr) (if_neg (fun h=>((countZero _).mp h r) rfl)),mul_zero]

theorem expansion_eq (a : ℕ→ℝ) (l : Axis→ℝ) (t : ℝ) :
    expansion a l t=∑ s : Finset Axis,t^(5-s.card)*coefficient a l s := by
  classical
  unfold expansion coefficient
  simp_rw [word_expansion,Finset.mul_sum]
  calc
    _ = ∑ j ∈ range 4, ∑ s : Finset Axis, ∑ w : Fin j→Axis,
        ((3:ℕ).choose j:ℝ)*(t^(5-s.card)*(if ∀r,w r∈s then
          (∏ k∈s,2*a (multiplicity w k))*(∏ k∈sᶜ,l k) else 0)) := by
        apply sum_congr rfl;intro j _;rw [sum_comm]
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro s _
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro w _
      ring

theorem coefficient_empty (a : ℕ→ℝ) (l : Axis→ℝ) : coefficient a l ∅=∏k,l k := by
  classical
  simp [coefficient,sum_range_succ]

theorem coefficient_singleton (a : ℕ→ℝ) (l : Axis→ℝ) (k : Axis) :
    coefficient a l {k} = 2*(∑ j∈range 4,((3:ℕ).choose j:ℝ)*a j)*(∏ m∈({k}:Finset Axis)ᶜ,l m) := by
  classical
  have eq (j : ℕ) : (∑ w : Fin j→Axis, if ∀r,w r∈({k}:Finset Axis) then
      (∏ m∈({k}:Finset Axis),2*a (multiplicity w m))*(∏m∈({k}:Finset Axis)ᶜ,l m) else 0)=
      2*a j * (∏m∈({k}:Finset Axis)ᶜ,l m) := by
    let w0 : Fin j→Axis := fun _=>k
    rw [sum_eq_single w0]
    · simp [w0,multiplicity]
    · intro w _ ne
      apply if_neg
      intro h;exact ne (funext (fun r=>mem_singleton.mp (h r)))
    · simp
  unfold coefficient;simp_rw [eq]
  rw [mul_sum,sum_mul]
  apply sum_congr rfl;intro j _;ring

/-- The contribution of all strata with at least two exterior coordinates is bounded by a
constant times t³ for every t ≥ 1. -/
theorem edges_bounded (a : ℕ→ℝ) (l : Axis→ℝ) {t : ℝ} (ht : 1≤t) :
    |∑ s∈(univ : Finset (Finset Axis)).filter (fun s=>2≤s.card),t^(5-s.card)*coefficient a l s| ≤
      (∑s : Finset Axis, |coefficient a l s|)*t^3 := by
  classical
  let big:Finset (Finset Axis):=univ.filter (fun s=>2≤s.card)
  calc
    _ ≤ ∑s∈big, |t^(5-s.card)*coefficient a l s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑s∈big, |coefficient a l s| *t^3 := by
      apply sum_le_sum;intro s hs
      have hc : 2≤s.card := (mem_filter.mp hs).2
      rw [abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans ht) _),mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (abs_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>abs_nonneg _)) (by positivity)
theorem expansion_remainder (a : ℕ→ℝ) (l : Axis→ℝ) {t : ℝ} (ht : 1≤t) :
    |expansion a l t - t^5*(∏ k,l k) -
      t^4*(2*(∑ j∈range 4,((3:ℕ).choose j:ℝ)*a j))*(∑ k,∏ m∈({k}:Finset Axis)ᶜ,l m)| ≤
        (∑ s : Finset Axis, |coefficient a l s|)*t^3 := by
  classical
  let term (s : Finset Axis) := t^(5-s.card)*coefficient a l s
  let edges:Finset (Finset Axis):=univ.filter (fun s=>2≤s.card)
  let faces:Finset (Finset Axis):=(univ : Finset Axis).image (fun k=>{k})
  have ff : Disjoint faces edges := by
    apply disjoint_left.mpr;intro s hs he
    obtain ⟨k,_,rfl⟩:=mem_image.mp hs
    simpa [edges] using he
  have ef : ∅∉faces∪edges := by simp [faces,edges]
  have split : (univ : Finset (Finset Axis))=insert ∅ (faces∪edges) := by
    ext s
    simp only [mem_univ,true_iff,mem_insert,mem_union]
    by_cases zero : s.card=0
    · exact Or.inl (card_eq_zero.mp zero)
    · by_cases one : s.card=1
      · obtain ⟨k,rfl⟩:=card_eq_one.mp one
        exact Or.inr (Or.inl (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have f : (∑ s∈faces,term s) =
      t^4*(2*(∑ j∈range 4,((3:ℕ).choose j:ℝ)*a j))*(∑ k,∏ m∈({k}:Finset Axis)ᶜ,l m) := by
    unfold faces
    rw [sum_image (fun i _ j _ e=>singleton_inj.mp e),mul_sum]
    apply sum_congr rfl;intro k _
    simp [term,coefficient_singleton];ring
  have z : term ∅=t^5*(∏ k,l k) := by simp [term,coefficient_empty]
  have eq : expansion a l t=term ∅+((∑s∈faces,term s)+∑s∈edges,term s) := by
    rw [expansion_eq];change (∑ s : Finset Axis,term s)=_
    rw [split,sum_insert ef,sum_union ff]
  rw [eq,z,f]
  convert edges_bounded a l ht using 2
  ring
end BoxTrial
end

section
namespace BoxTrial
open MeasureTheory Finset
abbrev V := EuclideanSpace ℝ Axis

theorem integral_tensor {𝕜 : Type*} [RCLike 𝕜] (f : Axis→ℝ→𝕜) :
    (∫ x : V,∏ k,f k (x k))=∏ k,∫ x,f k x := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have h : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  exact (h.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x=>∏ k,f k (x k))).trans
    (integral_fintype_prod_volume_eq_prod f)

theorem integrable_tensor {𝕜 : Type*} [RCLike 𝕜] {f : Axis→ℝ→𝕜} (hf : ∀ k,Integrable (f k)) :
    Integrable (fun x : V=>∏ k,f k (x k)) := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have h : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  exact (h.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr (Integrable.fin_nat_prod hf)

/-- The weak derivative field for an ordered word of coordinate directions. -/
def field (a b : Axis→ℝ) {j : ℕ} (w : Fin j→Axis) (x : V) :=
  ∏ k,plateau (a k) (b k) (multiplicity w k) (x k)

def trial (a b : Axis→ℝ) (x : V) := ∏ k,plateau (a k) (b k) 0 (x k)

theorem trial_one {a b : Axis→ℝ} {x : V} (hx : ∀ k,x k∈Set.Icc (a k) (b k)) : trial a b x=1 := by
  simp [trial,plateau,glue,not_lt.mpr (hx _).1,not_lt.mpr (hx _).2]

theorem field_integrable {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {j : ℕ} (w : Fin j→Axis) :
    Integrable (field a b w) := integrable_tensor (fun k=>plateau_integrable (hab k) _)

theorem field_square {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {j : ℕ} (w : Fin j→Axis) :
    Integrable (fun x=>field a b w x^2) ∧
    (∫ x,field a b w x^2)= ∏ k,((if multiplicity w k=0 then b k-a k else 0)+2*tailEnergy (multiplicity w k)) := by
  simp_rw [field,←prod_pow]
  exact ⟨integrable_tensor (fun k=>(plateau_square (hab k) _).1),
    (integral_tensor _).trans (prod_congr rfl (fun k _=>(plateau_square (hab k) _).2))⟩

def trialEnergy (a b : Axis→ℝ) := ∑ j∈range 4,((3:ℕ).choose j:ℝ)*∑ w : Fin j→Axis,∫ x,field a b w x^2

theorem energy_expansion {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {t : ℝ} (ht : 0≤t) :
    trialEnergy (fun k=>t*a k) (fun k=>t*b k)=expansion tailEnergy (fun k=>b k-a k) t := by
  unfold trialEnergy expansion
  simp_rw [(field_square (fun k=>mul_le_mul_of_nonneg_left (hab k) ht) _).2,←mul_sub]
end BoxTrial
end

section
namespace BoxTrial
open Complex MeasureTheory Finset Real
open scoped FourierTransform RealInnerProductSpace

theorem fourier_tensor (f : Axis→ℝ→ℝ) (u : V) :
    𝓕 (fun x : V=>((∏k,f k (x k):ℝ):ℂ)) u=∏k,𝓕 (fun x=>(f k x:ℂ)) (u k) := by
  rw [Real.fourier_eq']
  simp_rw [line_fourier]
  rw [←integral_tensor]
  apply integral_congr_ae
  filter_upwards with x
  rw [prod_mul_distrib,ofReal_prod,smul_eq_mul]
  congr 1
  unfold phase multiplier
  rw [←Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  push_cast
  simp only [mul_assoc,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl;intro i _
  simp [Real.inner_apply];ring

theorem frequency_count {j : ℕ} (w : Fin j→Axis) (u : V) :
    (∏ k,multiplier (u k)^multiplicity w k)=∏ r,multiplier (u (w r)) := by
  simpa [multiplicity] using prod_fiberwise' univ w (fun k=>multiplier (u k))

theorem field_fourier {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {j : ℕ} (hj : j≤3) (w : Fin j→Axis) (u : V) :
    𝓕 (fun x=>(field a b w x:ℂ)) u=(∏ r,multiplier (u (w r)))*𝓕 (fun x=>(trial a b x:ℂ)) u := by
  unfold field trial
  rw [fourier_tensor,fourier_tensor,←frequency_count,←prod_mul_distrib]
  apply prod_congr rfl;intro k _
  exact plateau_fourier (hab k) (le_trans (by simpa [multiplicity] using (card_filter_le univ (fun r=>w r=k))) hj) _

theorem trial_continuous {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) : Continuous (trial a b) := by
  apply continuous_finsetProd;intro k _
  exact (plateau_continuous (hab k) (by decide : 0<3)).comp (PiLp.continuous_apply _ _ k)

/-- The actual five-dimensional tensor trial has volume and face terms and a uniformly
bounded third-order remainder on every positively dilated box. -/
theorem trial_face_estimate {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) :
    ∃ C : ℝ, ∀ t : ℝ, 1≤t →
    |trialEnergy (fun k=>t*a k) (fun k=>t*b k) - t^5*(∏ k,(b k-a k))
       - 6*t^4*(∑ k,∏ m∈({k}:Finset Axis)ᶜ,(b m-a m))|≤C*t^3 := by
  refine ⟨∑ s : Finset Axis, |coefficient tailEnergy (fun k=>b k-a k) s|,fun t ht=>?_⟩
  rw [energy_expansion hab (zero_le_one.trans ht)]
  have h:=expansion_remainder tailEnergy (fun k=>b k-a k) ht
  rw [total_tail_energy] at h
  convert h using 3 <;> ring
end BoxTrial
end
