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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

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

section
namespace BanachMagnitude
open Real Filter Topology Finset
open scoped RealInnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]
def energy {X : Type*} [PseudoMetricSpace X] (t : ℝ) (p : I→X) (a : I→ℝ) :=
  ∑ i,∑ j,a i*a j*exp (-(t*dist (p i) (p j)))

def radial (t : ℝ) (s a : I→ℝ) := ∑ i,∑ j,a i*a j*exp (-(t*sqrt (s i+s j)))
def correction (t : ℝ) (s a : I→ℝ) := ∑ i,(a i)^2*(1-exp (-(t*sqrt (2*s i))))
def euclid {m : ℕ} (s : I→ℝ) (i : I×Fin m) : EuclideanSpace ℝ (I×Fin m) :=
  EuclideanSpace.single i (sqrt (s i.1))

theorem euclid_norm {m : ℕ} (s : I→ℝ) (i : I×Fin m) : ‖euclid s i‖=sqrt (s i.1) := by
  classical
  simp [euclid,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

theorem euclid_dist {m : ℕ} {s : I→ℝ} (hs : ∀ i,0≤s i) {i j : I×Fin m} (ne : i≠j) :
    dist (euclid s i) (euclid s j) = sqrt (s i.1+s j.1) := by
  classical
  have h : inner ℝ (euclid s i) (euclid s j)=0 := by
    simp [euclid,EuclideanSpace.inner_single_left,EuclideanSpace.single,PiLp.single_apply,ne,Ne.symm ne]
  have H := norm_sub_sq_real (euclid s i) (euclid s j)
  rw [h,euclid_norm,euclid_norm,Real.sq_sqrt (hs _),Real.sq_sqrt (hs _)] at H
  rw [dist_eq_norm]
  apply Eq.symm
  apply (Real.sqrt_eq_iff_eq_sq (add_nonneg (hs _) (hs _)) (norm_nonneg _)).mpr
  linarith only [H]

theorem replicated_energy {m : ℕ} (hm : 0<m) {s : I→ℝ} (hs : ∀ i,0≤s i) (a : I→ℝ) (t : ℝ) :
    energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ)) =
      radial t s a + correction t s a/(m:ℝ) := by
  classical
  let k (i j : I) := exp (-(t*sqrt (s i+s j)))
  have K (i j : I×Fin m) : exp (-(t*dist (euclid s i) (euclid s j))) =
      k i.1 j.1 + if i=j then (1-k i.1 i.1) else 0 := by
    by_cases h : i=j
    · subst j; simp
    · simp [euclid_dist hs h,h,k]
  unfold energy
  simp_rw [K,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
    unfold radial
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [k]; field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']
  · simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold correction; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    dsimp [k]; rw [←two_mul]; field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']

theorem replicated_limit {s : I→ℝ} (hs : ∀ i,0≤s i) (a : I→ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => energy t (euclid (m:=n+1) s) (fun i => a i.1/(n+1:ℕ))) atTop (𝓝 (radial t s a)) := by
  simp_rw [replicated_energy (Nat.succ_pos _) hs]
  have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (correction t s a)
  simpa [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using H.const_add (radial t s a)

theorem euclidean_witness {s : I→ℝ} (hs : ∀ i,0≤s i) {a : I→ℝ} (hmass : (∑ i,a i)=1)
    {t r eta : ℝ} (hr : ∀ i,sqrt (s i)≤r) (hsmall : radial t s a<eta) :
    ∃ m : ℕ, 0<m ∧ (∀ i : I×Fin m, ‖euclid s i‖≤r) ∧
      (∑ i : I×Fin m, a i.1/(m:ℝ))=1 ∧ energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ))<eta := by
  obtain ⟨n,hn⟩ := ((replicated_limit hs a t).eventually (eventually_lt_nhds hsmall)).exists
  refine ⟨n+1,Nat.succ_pos _,fun i => (euclid_norm _ _).trans_le (hr i.1),?_,hn⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  convert hmass using 1
  apply Finset.sum_congr rfl; intro i _; field_simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | ∃ (m : ℕ) (p : Fin m→X) (a : Fin m→ℝ),
    (∀ i,p i∈S) ∧ (∑ i,a i)=1 ∧ 0<energy t p a ∧ r=(energy t p a)⁻¹}
def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0<step n := by unfold step; positivity
theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Witnesses (X : Type*) [NormedAddCommGroup X] where
  dim (n : ℕ) : ℕ
  points (n : ℕ) : Fin (dim n)→X
  weights (n : ℕ) : Fin (dim n)→ℝ
  unit_mass (n : ℕ) : ∑ i,weights n i=1
  small_radius (n : ℕ) (i : Fin (dim n)) : ‖points n i‖≤step n
  positive_energy (n : ℕ) : 0<energy (step n) (points n) (weights n)
  small_energy (n : ℕ) : energy (step n) (points n) (weights n)<step n

def carrier (W : Witnesses X) : Set X :=
  insert 0 (Set.range fun i : (n : ℕ) × Fin (W.dim n) => W.points i.1 i.2)
def housing (W : Witnesses X) := closure (convexHull ℝ (carrier W))
theorem housing_convex (W : Witnesses X) : Convex ℝ (housing W) := (convex_convexHull ℝ _).closure
theorem carrier_in (W : Witnesses X) : carrier W⊆housing W := (subset_convexHull ℝ _).trans subset_closure

theorem housing_compact [CompleteSpace X] (W : Witnesses X) : IsCompact (housing W) := by
  have levels : Tendsto (fun i : (n : ℕ) × Fin (W.dim n) => i.1) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro n; rw [Filter.eventually_cofinite]
    apply ((Finset.range n).sigma (fun k => (Finset.univ : Finset (Fin (W.dim k))))).finite_toSet.subset
    intro i hi; simpa using (lt_of_not_ge hi)
  have Z : Tendsto (fun i : (n : ℕ) × Fin (W.dim n) => W.points i.1 i.2) cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => W.small_radius i.1 i.2) (step_zero.comp levels)
  exact Z.isCompact_insert_range_of_cofinite.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete

theorem housing_unbounded (W : Witnesses X) {t : ℝ} (ht : 0<t) : ¬BddAbove (ratios (housing W) t) := by
  rintro ⟨B,hB⟩
  obtain ⟨n,hn,hn'⟩ := ((step_zero.eventually (eventually_lt_nhds ht)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop B))).exists
  let q := step n/t
  have hq : 0≤q := div_nonneg (step_pos _).le ht.le
  have hq' : q≤1 := (div_le_one ht).mpr hn.le
  let p i := q • W.points n i
  have mem (i : Fin (W.dim n)) : p i∈housing W :=
    ((housing_convex W).starConvex (carrier_in W (Or.inl rfl))).smul_mem
      (carrier_in W (Or.inr ⟨⟨n,i⟩,rfl⟩)) hq hq'
  have E : energy t p (W.weights n)=energy (step n) (W.points n) (W.weights n) := by
    unfold energy
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [p,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
    unfold q; congr 2; field_simp
  have H := hB (show (energy t p (W.weights n))⁻¹∈ratios (housing W) t from
    ⟨_,p,W.weights n,mem,W.unit_mass n,E ▸ W.positive_energy n,rfl⟩)
  rw [E] at H
  have I := one_div_lt_one_div_of_lt (W.positive_energy n) (W.small_energy n)
  rw [step,one_div_one_div] at I
  rw [←one_div,step] at H
  linarith

theorem compact_obstruction [CompleteSpace X] (W : Witnesses X) :
    ∃ K : Set X, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) :=
  ⟨housing W,carrier_in W (Or.inl rfl),housing_compact W,housing_convex W,fun _ ht => housing_unbounded W ht⟩

end BanachMagnitude

namespace BanachMagnitude
open Real Finset Filter Topology
open scoped ENNReal

abbrev SequenceSpace := lp (fun _ : ℕ => ℝ) 1
def leaf (k : ℕ) : SequenceSpace := lp.single 1 k (step k)
def starSet : Set SequenceSpace := closure (convexHull ℝ (insert 0 (Set.range leaf)))
def sites (n : ℕ) : Fin (n+1)→SequenceSpace := Fin.cases 0 (fun j => leaf j)
def height (t : ℝ) (n : ℕ) : Fin (n+1)→ℝ := Fin.cases 1 (fun j => exp (-(t*step j)))
def leaves (t : ℝ) (k : ℕ) := (1+exp (-(t*step k)))⁻¹
def weights (t : ℝ) (n : ℕ) : Fin (n+1)→ℝ :=
  Fin.cases (1-∑ j : Fin n,leaves t j*exp (-(t*step j))) (fun j => leaves t j)
def mass (t : ℝ) (n : ℕ) := ∑ i, weights t n i

theorem leaf_norm (n : ℕ) : ‖leaf n‖=step n := by
  rw [leaf,lp.norm_single (by simp),Real.norm_eq_abs,abs_of_pos (step_pos _)]
theorem leaf_dist {i j : ℕ} (h : i≠j) : dist (leaf i) (leaf j)=step i+step j := by
  have T := lp.hasSum_norm (p:=1) (by simp) (leaf i-leaf j)
  have eq (k : ℕ) : |leaf i k-leaf j k| = (if k=i then step i else 0)+(if k=j then step j else 0) := by
    by_cases a : k=i
    · subst k; simp [leaf,Pi.single,Function.update,h,abs_of_pos (step_pos _)]
    · by_cases b : k=j
      · subst k; simp [leaf,Pi.single,Function.update,a,abs_of_pos (step_pos _)]
      · simp [leaf,Pi.single,Function.update,a,b]
  simp [lp.coeFn_sub,Real.norm_eq_abs,eq] at T
  rw [dist_eq_norm]
  exact T.unique ((hasSum_ite_eq i (step i)).add (hasSum_ite_eq j (step j)))

theorem star_kernel (t : ℝ) (n : ℕ) (i j : Fin (n+1)) :
    exp (-(t*dist (sites n i) (sites n j))) = height t n i*height t n j+
      if i=j then 1-height t n i^2 else 0 := by
  by_cases eq : i=j
  · subst j; simp; ring
  · rw [if_neg eq,add_zero]
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact (eq rfl).elim
      | succ j => simp [sites,height,leaf_norm]
    | succ i => cases j using Fin.cases with
      | zero => simp [sites,height,leaf_norm]
      | succ j =>
        have neq : (i:ℕ)≠(j:ℕ) := fun h => eq (congrArg Fin.succ (Fin.ext h))
        simp [sites,height,leaf_dist neq,←Real.exp_add,mul_add,neg_add,add_comm]

theorem rows (t : ℝ) (n : ℕ) (i : Fin (n+1)) :
    ∑ j, weights t n j*exp (-(t*dist (sites n i) (sites n j)))=1 := by
  have sumq : (∑ j, weights t n j*height t n j)=1 := by
    rw [Fin.sum_univ_succ]; simp [weights,height]
  simp_rw [star_kernel,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [show ∀ j, weights t n j*(height t n i*height t n j)=height t n i*(weights t n j*height t n j) from fun j => by ring]
  rw [←Finset.mul_sum,sumq,mul_one]
  cases i using Fin.cases with
  | zero => simp [height]
  | succ i =>
    simp only [height,weights,Fin.cases_succ,leaves]
    field_simp [show 1+exp (-(t*step i))≠0 by positivity]; ring

theorem mass_formula (t : ℝ) (n : ℕ) :
    mass t n=1+∑ j : Fin n, (1-exp (-(t*step j)))/(1+exp (-(t*step j))) := by
  rw [mass,Fin.sum_univ_succ]
  simp only [weights,Fin.cases_zero,Fin.cases_succ]
  rw [show ∀ a b : ℝ,1-a+b=1+(b-a) from fun _ _ => by ring,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  unfold leaves; ring

theorem mass_pos {t : ℝ} (ht : 0≤t) (n : ℕ) : 0<mass t n := by
  rw [mass_formula]
  have z (j : Fin n) : 0≤(1-exp (-(t*step j)))/(1+exp (-(t*step j))) := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (step_pos _).le)))
  linarith [Finset.sum_nonneg (s:=univ) (fun j _ => z j)]

theorem star_quotient {t : ℝ} (ht : 0≤t) (n : ℕ) : mass t n∈ratios starSet t := by
  let M := mass t n
  have pos : 0<M := mass_pos ht n
  let a (i : Fin (n+1)) := weights t n i/M
  have C : (∑ i,a i)=1 := by
    unfold a; rw [←Finset.sum_div]; exact div_self pos.ne'
  have E : energy t (sites n) a=1/M := by
    unfold energy
    have term (i j : Fin (n+1)) : a i*a j*exp (-(t*dist (sites n i) (sites n j)))=
        a i/M*(weights t n j*exp (-(t*dist (sites n i) (sites n j)))) := by unfold a; ring
    simp_rw [term,←Finset.mul_sum,rows,mul_one]
    rw [←Finset.sum_div,C]
  refine ⟨n+1,sites n,a,?_,C,E ▸ one_div_pos.mpr pos,by simp [E,M]⟩
  intro i
  apply ((subset_convexHull ℝ _).trans subset_closure : insert 0 (Set.range leaf)⊆starSet)
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨_,rfl⟩

theorem mass_lower {t : ℝ} (ht : 0<t) (n : ℕ) :
    1+(t/(2*(1+t)))*(∑ j∈Finset.range n,step j) ≤ mass t n := by
  rw [mass_formula,Fin.sum_univ_eq_sum_range (fun j => (1-exp (-(t*step j)))/(1+exp (-(t*step j)))) n,Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  let x := t*step j
  have sx : 0≤x := mul_nonneg ht.le (step_pos _).le
  have xle : x≤t := by
    have h : step j≤1 := by unfold step; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  have H := Real.add_one_le_exp x
  have e := Real.one_le_exp sx
  have A : 0≤exp x := (Real.exp_pos _).le
  rw [show -(t*step j) = -x from rfl, Real.exp_neg]
  have rwQ : (1-(exp x)⁻¹)/(1+(exp x)⁻¹)=(exp x-1)/(exp x+1) := by
    field_simp [ne_of_gt (Real.exp_pos x), show 0<exp x+1 by positivity] <;> ring
  rw [rwQ]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change x*(exp x+1) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr xle) (sub_nonneg.mpr e),mul_nonneg sx (sub_nonneg.mpr e)]

theorem l1_counterexample : IsCompact starSet ∧ Convex ℝ starSet ∧ 0∈starSet ∧ ∀ t>0, ¬BddAbove (ratios starSet t) := by
  have tend : Tendsto leaf atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [leaf_norm] using step_zero)
  refine ⟨tend.isCompact_insert_range.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete,
    (convex_convexHull ℝ _).closure,subset_closure ((subset_convexHull ℝ _) (Or.inl rfl)),?_⟩
  rintro t ht ⟨B,hB⟩
  have rate : 0<t/(2*(1+t)) := by positivity
  have T : Tendsto (fun n : ℕ => ∑ j∈Finset.range n,step j) atTop atTop := by
    simpa [step] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn⟩ := (T.eventually (eventually_gt_atTop ((B-1)/(t/(2*(1+t)))))).exists
  have H := hB (star_quotient ht.le n)
  have L := mass_lower ht n
  have G := (div_lt_iff₀ rate).mp hn
  linarith

end BanachMagnitude

namespace BanachMagnitude
open Real Set Filter MeasureTheory Topology
def gaussian (x : ℝ) := exp (-x^2)
def rootChange (a x : ℝ) := x-a/x
def inverseChange (a x : ℝ) := a/x

theorem root_image {a : ℝ} (ha : 0<a) : rootChange a '' Ioi 0=univ := by
  apply Set.eq_univ_of_forall
  intro u
  let d := sqrt (u^2+4*a)
  have h : d^2=u^2+4*a := Real.sq_sqrt (by positivity)
  have hpos : 0<d := Real.sqrt_pos.mpr (by positivity)
  have x : 0<(u+d)/2 := by nlinarith
  refine ⟨(u+d)/2,x,?_⟩
  unfold rootChange
  field_simp [x.ne', show u+d≠0 by linarith]
  nlinarith

theorem reciprocal_image {a : ℝ} (ha : 0<a) : inverseChange a '' Ioi 0=Ioi 0 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩; exact div_pos ha hz
  · intro hx
    exact ⟨a/x,div_pos ha hx,by dsimp [inverseChange]; field_simp⟩

theorem shifted_gaussian {a : ℝ} (ha : 0<a) :
    (∫ x in Ioi (0:ℝ), gaussian x*exp (-((a/x)^2))) = exp (-2*a)*sqrt π/2 := by
  let D := Ioi (0:ℝ)
  let g (x : ℝ) := gaussian (rootChange a x)
  let j (x : ℝ) := a/x^2
  have du (x : ℝ) (hx : x∈D) : HasDerivWithinAt (rootChange a) (1+j x) D x := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) (ne_of_gt hx))
    convert H using 1 <;> first | rfl | (simp [j]; ring)
  have dv (x : ℝ) (hx : x∈D) : HasDerivWithinAt (inverseChange a) (-(j x)) D x := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (hasDerivAt_const x a).div (hasDerivAt_id x) (ne_of_gt hx)
    convert H using 1 <;> first | rfl | (simp [j]; ring)
  have iu : InjOn (rootChange a) D := by
    apply StrictMonoOn.injOn
    intro x hx y hy lt
    have H := div_lt_div_of_pos_left ha hx lt
    unfold rootChange
    linarith
  have iv : InjOn (inverseChange a) D := by
    intro x hx y hy eq
    change a/x=a/y at eq
    field_simp [ne_of_gt hx,ne_of_gt hy] at eq
    nlinarith [ha.ne']
  have jpos (x : ℝ) : 0≤j x := div_nonneg ha.le (sq_nonneg _)
  have gpos (x : ℝ) : 0≤g x := (exp_pos _).le
  have val (x : ℝ) (hx : x∈D) : g (inverseChange a x)=g x := by
    dsimp [g,gaussian,rootChange,inverseChange]
    have e : a/(a/x)=x := by field_simp [ne_of_gt hx]
    rw [e]
    congr 1; ring
  have addEq (x : ℝ) : |1+j x| • gaussian (rootChange a x) = g x+j x*g x := by
    rw [abs_of_nonneg (by linarith [jpos x]),smul_eq_mul]; dsimp [g]; ring
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi du iu gaussian
  rw [root_image ha,setIntegral_univ] at jac
  simp_rw [addEq] at jac
  have norm : (∫ x:ℝ,gaussian x)=sqrt π := by simpa [gaussian] using integral_gaussian (1:ℝ)
  rw [norm] at jac
  have allInt : IntegrableOn (fun x => g x+j x*g x) D := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi du iu (g:=gaussian)
    rw [root_image ha,integrableOn_univ] at h
    simp_rw [addEq] at h
    apply h.mp
    unfold gaussian
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have ig : IntegrableOn g D := by
    apply allInt.mono'
    · unfold g rootChange gaussian; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (gpos x)]
      linarith [mul_nonneg (jpos x) (gpos x)]
  have ij : IntegrableOn (fun x => j x*g x) D := by
    apply allInt.mono'
    · unfold j g rootChange gaussian; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (jpos x) (gpos x))]
      linarith [gpos x]
  have swap := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dv iv g
  rw [reciprocal_image ha] at swap
  have right : (∫ x in D,|-(j x)| • g (inverseChange a x)) = ∫ x in D,j x*g x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change |-(j x)| • g (inverseChange a x) = j x*g x
    rw [val x hx,abs_neg,abs_of_nonneg (jpos x),smul_eq_mul]
  rw [right] at swap
  rw [integral_add ig ij,←swap] at jac
  have term (x : ℝ) (hx : x∈D) : gaussian x*exp (-((a/x)^2))= exp (-2*a)*g x := by
    dsimp [gaussian,g,rootChange]
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    field_simp [ne_of_gt hx]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi term,integral_const_mul]
  linarith only [congrArg (fun r : ℝ => exp (-2*a)*r) jac]

def rate (t x : ℝ) := (t/(2*x))^2

theorem levy_laplace {t s : ℝ} (ht : 0<t) (hs : 0≤s) :
    (∫ x in Ioi (0:ℝ),gaussian x*exp (-(s*rate t x)))=sqrt π/2*exp (-(t*sqrt s)) := by
  rcases hs.eq_or_lt with e|pos
  · subst s; simp [gaussian,show (∫ x in Ioi (0:ℝ),exp (-x^2))=sqrt π/2 by simpa using integral_gaussian_Ioi (1:ℝ)]
  · let a := t*sqrt s/2
    have H := shifted_gaussian (a:=a) (by dsimp [a]; positivity)
    have E (x : ℝ) : s*rate t x=(a/x)^2 := by
      unfold rate a
      simp only [div_pow,mul_pow,Real.sq_sqrt hs]; ring
    simp_rw [E]
    rw [H]
    dsimp [a]
    ring_nf

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset Polynomial
open scoped Polynomial

def oscillating : ℕ→ℝ[X]
  | 0 => X
  | k+1 => C 2 * (oscillating k)^2-1

theorem degree_le (k : ℕ) : (oscillating k).natDegree ≤ 2^k := by
  induction k with
  | zero => simp [oscillating]
  | succ k ih =>
    rw [oscillating,pow_succ]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_pow_le_of_le 2 ih).trans_eq (Nat.mul_comm _ _)
    · simp

theorem endpoint (k : ℕ) : (oscillating k).eval 1=1 := by
  induction k with
  | zero => simp [oscillating]
  | succ k ih => norm_num [oscillating,ih]

theorem oscillating_bounded {x : ℝ} (hx : |x|≤1) (k : ℕ) : |(oscillating k).eval x|≤1 := by
  induction k with
  | zero => simpa [oscillating] using hx
  | succ k ih =>
    rw [oscillating,eval_sub,eval_mul,eval_C,eval_pow,eval_one,abs_le]
    constructor <;> nlinarith [sq_nonneg ((oscillating k).eval x), show ((oscillating k).eval x)^2≤1 by nlinarith [sq_le_sq.mpr (by simpa using ih : |(oscillating k).eval x|≤|(1:ℝ)|)]]

theorem endpoint_deriv (k : ℕ) : HasDerivAt (oscillating k).eval ((4:ℝ)^k) 1 := by
  induction k with
  | zero =>
    simp only [oscillating,eval_X,pow_zero]
    convert! hasDerivAt_id (1:ℝ) using 1
  | succ k ih =>
    have h := (((ih.pow 2).const_mul 2).sub_const 1)
    convert h using 1
    · funext x; simp [oscillating]
    · rw [endpoint,pow_succ]; ring

theorem powers_tendsto {f : ℝ→ℝ} {v : ℝ} (df : HasDerivAt f v 0) (f0 : f 0=1) :
    Tendsto (fun n : ℕ => f (step n)^(n+1)) atTop (𝓝 (exp v)) := by
  have logD := df.log (show f 0≠0 by rw [f0]; norm_num)
  have slope := logD.tendsto_slope_zero_right
  have stepR : Tendsto step atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨step_zero,.of_forall step_pos⟩
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*log (f (step n))) atTop (𝓝 v) := by
    simpa [f0,Function.comp_def,step,smul_eq_mul] using slope.comp stepR
  have E := (Real.continuous_exp.tendsto v).comp lim
  have pos := (df.continuousAt.tendsto.comp step_zero).eventually (eventually_gt_nhds (show 0<f 0 by rw [f0]; norm_num))
  apply E.congr'
  filter_upwards [pos] with n hn
  change exp (((n:ℝ)+1)*log (f (step n))) = _
  change 0<f (step n) at hn
  rw [show (n:ℝ)+1=(n+1:ℕ) by simp,Real.exp_nat_mul,Real.exp_log hn]

theorem approx_limit (k : ℕ) (w : ℝ) :
    Tendsto (fun n : ℕ => ((oscillating k).eval (exp (-(w*step n))))^(n+1))
      atTop (𝓝 (exp (-((4:ℝ)^k*w)))) := by
  let f (x : ℝ) := exp (-(w*x))
  have D : HasDerivAt f (-w) 0 := by
    simpa [f] using (((hasDerivAt_id (0:ℝ)).const_mul w).neg.exp)
  have h : HasDerivAt (fun x => (oscillating k).eval (f x)) (-((4:ℝ)^k*w)) 0 := by
    have p : f 0=1 := by simp [f]
    have e := endpoint_deriv k
    rw [←p] at e
    simpa [Function.comp_def] using e.comp 0 D
  exact powers_tendsto h (by simp [f,endpoint])

def denominator (k n : ℕ) := (n+1)*2^k
def polynomialWeight (k n : ℕ) (i : Fin (denominator k n+1)) := ((oscillating k)^(n+1)).coeff i
def radius (b : ℝ) (k n : ℕ) (i : Fin (denominator k n+1)) := b*i/(denominator k n : ℝ)

theorem denominator_pos (k n : ℕ) : 0<denominator k n := by unfold denominator; positivity
theorem radius_bounds {b : ℝ} (hb : 0≤b) (k n : ℕ) (i : Fin (denominator k n+1)) :
    0≤radius b k n i ∧ radius b k n i≤b := by
  have den : 0<(denominator k n:ℝ) := by exact_mod_cast denominator_pos k n
  refine ⟨by unfold radius; positivity,?_⟩
  rw [radius,div_le_iff₀ den]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hb

theorem polynomial_sum (k n : ℕ) (x : ℝ) :
    ∑ i : Fin (denominator k n+1), polynomialWeight k n i*x^(i:ℕ)=((oscillating k).eval x)^(n+1) := by
  rw [←eval_pow,eval_eq_sum_range' (n:=denominator k n+1)
    (Nat.lt_succ_of_le (natDegree_pow_le_of_le (n+1) (degree_le k))) x]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ((oscillating k)^(n+1)).coeff i * x^i) _
theorem polynomial_mass (k n : ℕ) : ∑ i, polynomialWeight k n i=1 := by simpa [endpoint] using polynomial_sum k n 1

theorem laplace_sum (k n : ℕ) (b z : ℝ) :
    ∑ i,polynomialWeight k n i*exp (-(radius b k n i*z))=
      ((oscillating k).eval (exp (-((b*z/(2:ℝ)^k)*step n))))^(n+1) := by
  rw [←polynomial_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Real.exp_nat_mul]
  congr 2
  simp only [radius,denominator,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,step]
  field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

theorem energy_limit_formula (k : ℕ) (b z : ℝ) :
    Tendsto (fun n => ∑ i,polynomialWeight k n i*exp (-(radius b k n i*z))) atTop (𝓝 (exp (-((2:ℝ)^k*b*z)))) := by
  simp_rw [laplace_sum]
  have e : (4:ℝ)^k*(b*z/2^k)=2^k*b*z := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm, pow_mul]
    field_simp
  simpa only [e] using approx_limit k (b*z/2^k)

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Finset Topology MeasureTheory Set

def normalizer := sqrt π/2
theorem normalizer_pos : 0<normalizer := by unfold normalizer; positivity
theorem gaussian_integrable : Integrable gaussian := by
  unfold gaussian; simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
theorem envelope {s : ℝ} (hs : 0≤s) (t : ℝ) :
    Integrable (fun x => gaussian x*exp (-(s*rate t x))) := by
  apply gaussian_integrable.mono'
  · unfold gaussian rate; fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤gaussian x from (exp_pos _).le) (exp_pos _).le)]
    apply mul_le_of_le_one_right (exp_pos _).le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (sq_nonneg _)))

theorem radial_integral {I : Type*} [Fintype I] {s : I→ℝ} (hs : ∀ i,0≤s i) (a : I→ℝ) {t : ℝ} (ht : 0<t) :
    (∫ x in Ioi (0:ℝ),gaussian x*(∑ i,a i*exp (-(s i*rate t x)))^2) =
      normalizer * radial t s a := by
  let f (i j : I) (x : ℝ) := (a i*a j)*(gaussian x*exp (-((s i+s j)*rate t x)))
  have fi (i j : I) : IntegrableOn (f i j) (Ioi 0) := (envelope (add_nonneg (hs i) (hs j)) t).integrableOn.const_mul _
  have eq (x : ℝ) : gaussian x*(∑ i,a i*exp (-(s i*rate t x)))^2=∑ i,∑ j,f i j x := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    unfold f
    rw [add_mul,neg_add,Real.exp_add]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => fi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => fi _ j)]
  simp only [f,integral_const_mul,levy_laplace ht (add_nonneg (hs _) (hs _))]
  simp only [radial,Finset.mul_sum,normalizer]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem radial_convergence {b t : ℝ} (hb : 0≤b) (ht : 0<t) (k : ℕ) :
    Tendsto (fun n => radial t (radius b k n) (polynomialWeight k n)) atTop
      (𝓝 (exp (-(t*sqrt (2*((2:ℝ)^k*b)))))) := by
  let M (k n : ℕ) (x : ℝ) := ∑ i,polynomialWeight k n i*exp (-(radius b k n i*rate t x))
  have h := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=fun n x => gaussian x*(M k n x)^2)
    (f:=fun x => gaussian x*exp (-((2*((2:ℝ)^k*b))*rate t x))) gaussian (fun n => by unfold M gaussian rate; fun_prop) gaussian_integrable.integrableOn
  have absM (n : ℕ) (x : ℝ) : |M k n x|≤1 := by
    unfold M
    rw [laplace_sum,abs_pow]
    apply pow_le_one₀ (abs_nonneg _) (oscillating_bounded _ k)
    rw [abs_of_pos (exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg (mul_nonneg hb (sq_nonneg _)) (by positivity)) (step_pos _).le)
  have limM (x : ℝ) := energy_limit_formula k b (rate t x)
  have L := h (fun n => .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤gaussian x from (exp_pos _).le) (sq_nonneg _))]
    apply mul_le_of_le_one_right (exp_pos _).le
    nlinarith [sq_le_sq.mpr (show |M k n x|≤|(1:ℝ)| by simpa using absM n x)]) (.of_forall fun x => by
      convert ((limM x).pow 2).const_mul (gaussian x) using 1
      rw [←Real.exp_nat_mul]; congr 3; push_cast; ring)
  change Tendsto (fun n => ∫ x in Ioi 0, gaussian x*(∑ i,polynomialWeight k n i*exp (-(radius b k n i*rate t x)))^2) _ _ at L
  simp_rw [radial_integral (fun i => (radius_bounds hb _ _ i).1) _ ht] at L
  rw [levy_laplace ht (show 0≤2*((2:ℝ)^k*b) by positivity)] at L
  change Tendsto _ _ (𝓝 (normalizer*exp (-(t*sqrt (2*((2:ℝ)^k*b)))))) at L
  have D := L.div_const normalizer
  simpa only [mul_div_cancel_left₀ _ normalizer_pos.ne'] using D

theorem radial_gap {b t eta : ℝ} (hb : 0<b) (ht : 0<t) (he : 0<eta) :
    ∃ (d : ℕ) (s a : Fin d→ℝ), (∀ i,0≤s i ∧ s i≤b) ∧ (∑ i,a i)=1 ∧ 0<radial t s a ∧ radial t s a<eta := by
  have P : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have A := ((P.atTop_mul_const hb).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have E := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((Real.tendsto_sqrt_atTop.comp A).const_mul_atTop ht))
  have close : ∀ᶠ k : ℕ in atTop,exp (-(t*sqrt (2*((2:ℝ)^k*b))))<eta := E.eventually (eventually_lt_nhds he)
  obtain ⟨k,hk⟩ := close.exists
  have R := radial_convergence hb.le ht k
  obtain ⟨n,hpos,hlo⟩ := ((R.eventually (eventually_gt_nhds (exp_pos _))).and
    (R.eventually (eventually_lt_nhds hk))).exists
  exact ⟨_,radius b k n,polynomialWeight k n,radius_bounds hb.le _ _,polynomial_mass _ _,hpos,hlo⟩

end BanachMagnitude

namespace BanachMagnitude
open InnerProductSpace
open Real Finset Filter Topology
open scoped RealInnerProductSpace

structure Block (t r eta : ℝ) where
  d : ℕ
  m : ℕ
  s : Fin d→ℝ
  a : Fin d→ℝ
  squares_nonneg (i : Fin d) : 0≤s i
  radius_bound (i : Fin d) : sqrt (s i)≤r
  mass_one : (∑ i : Fin d×Fin m, a i.1/(m:ℝ))=1
  positive : 0<energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ))
  small : energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ))<eta

theorem block_exists {t r eta : ℝ} (ht : 0<t) (hr : 0<r) (he : 0<eta) :
    Nonempty (Block t r eta) := by
  obtain ⟨d,s,a,hs,hm,pos,small⟩ := radial_gap (sq_pos_of_pos hr) ht he
  have T := replicated_limit (fun i => (hs i).1) a t
  obtain ⟨n,hpos,hsmall⟩ := ((T.eventually (eventually_gt_nhds pos)).and
    (T.eventually (eventually_lt_nhds small))).exists
  refine ⟨⟨d,n+1,s,a,fun i => (hs i).1,fun i => (Real.sqrt_le_iff.mpr ⟨hr.le,(hs i).2⟩),?_,hpos,hsmall⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  convert hm using 1
  apply Finset.sum_congr rfl; intro i _; field_simp

theorem energy_reindex {I J X : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace X]
    (e : I ≃ J) (t : ℝ) (p : J→X) (a : J→ℝ) :
    energy t (p ∘ e) (a ∘ e)=energy t p a := by
  unfold energy
  simp only [Function.comp_apply]
  calc
    _ = ∑ i : I, ∑ j : J, a (e i)*a j*exp (-(t*dist (p (e i)) (p j))) := by
      apply Finset.sum_congr rfl; intro i _
      exact e.sum_comp (fun j : J => a (e i)*a j*exp (-(t*dist (p (e i)) (p j))))
    _ = _ := e.sum_comp (fun i : J => ∑ j, a i*a j*exp (-(t*dist (p i) (p j))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem orthogonal_axes (hH : ¬FiniteDimensional ℝ H) : ∃ f : ℕ→H, Orthonormal ℝ f := by
  let b := Module.Basis.ofVectorSpace ℝ H
  haveI : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) := by
    by_contra! h
    letI : Finite (Module.Basis.ofVectorSpaceIndex ℝ H) := h
    exact hH (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ H)
  exact ⟨gramSchmidtNormed ℝ (b ∘ e),gramSchmidtNormed_orthonormal (b.linearIndependent.comp e e.injective)⟩

def diagPoint {I : Type*} (s : I→ℝ) (f : I→H) (i : I) := sqrt (s i) • f i
theorem diagPoint_norm {I : Type*} (s : I→ℝ) {f : I→H} (hf : Orthonormal ℝ f) (i : I) :
    ‖diagPoint s f i‖=sqrt (s i) := by simp [diagPoint,norm_smul,hf.norm_eq_one,abs_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs]
theorem diagPoint_dist {I : Type*} {s : I→ℝ} (hs : ∀ i,0≤s i) {f : I→H} (hf : Orthonormal ℝ f) {i j : I} (ne : i≠j) :
    dist (diagPoint s f i) (diagPoint s f j)=sqrt (s i+s j) := by
  rw [dist_eq_norm]; symm
  apply (Real.sqrt_eq_iff_eq_sq (add_nonneg (hs _) (hs _)) (norm_nonneg _)).mpr
  rw [norm_sub_sq_real,diagPoint_norm _ hf,diagPoint_norm _ hf,Real.sq_sqrt (hs _),Real.sq_sqrt (hs _)]
  simp [diagPoint,real_inner_smul_left,real_inner_smul_right,hf.inner_eq_zero ne]

def blockData (n : ℕ) : Block (step n) (step n) (step n) :=
  Classical.choice (block_exists (step_pos _) (step_pos _) (step_pos _))
abbrev Index (n : ℕ) := Fin (blockData n).d × Fin (blockData n).m
def encodeIndex (n : ℕ) : Index n ↪ ℕ :=
  ⟨fun i => Encodable.encode (⟨n,i⟩ : (k : ℕ) × Index k),by intro i j h; simpa using Encodable.encode_injective h⟩
def unitAxes (f : ℕ→H) (n : ℕ) : Index n→H := f ∘ encodeIndex n
def hPoints (f : ℕ→H) (n : ℕ) := diagPoint (fun i : Index n => (blockData n).s i.1) (unitAxes f n)
def hWeights (n : ℕ) (i : Index n) := (blockData n).a i.1/((blockData n).m:ℝ)
theorem hEnergy {f : ℕ→H} (hf : Orthonormal ℝ f) (n : ℕ) :
    energy (step n) (hPoints f n) (hWeights n) =
      energy (step n) (euclid (m:=(blockData n).m) (blockData n).s) (hWeights n) := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases e : i=j
  · subst j; simp
  · rw [hPoints,unitAxes,diagPoint_dist (fun i => (blockData n).squares_nonneg i.1) (hf.comp _ (encodeIndex n).injective) e,
      euclid_dist (blockData n).squares_nonneg e]

def hilbertWitness {f : ℕ→H} (hf : Orthonormal ℝ f) : Witnesses H where
  dim n := Fintype.card (Index n)
  points n := hPoints f n ∘ (Fintype.equivFin (Index n)).symm
  weights n := hWeights n ∘ (Fintype.equivFin (Index n)).symm
  unit_mass n := ((Fintype.equivFin (Index n)).symm.sum_comp (hWeights n)).trans (blockData n).mass_one
  small_radius n i := by
    unfold Function.comp hPoints unitAxes
    rw [diagPoint_norm _ (hf.comp _ (encodeIndex n).injective)]
    exact (blockData n).radius_bound _
  positive_energy n := by rw [energy_reindex,hEnergy hf]; exact (blockData n).positive
  small_energy n := by rw [energy_reindex,hEnergy hf]; exact (blockData n).small

theorem hilbert_unbounded [CompleteSpace H] (hH : ¬FiniteDimensional ℝ H) :
    ∃ K : Set H, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) := by
  obtain ⟨f,hf⟩ := orthogonal_axes hH
  exact compact_obstruction (hilbertWitness hf)

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Arbitrarily accurate nonexpansive Euclidean sections in each fixed finite dimension. -/
def EuclideanSections (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ d m : ℕ, ∃ f : ℕ→EuclideanSpace ℝ (Fin d×Fin m)→ₗ[ℝ] X,
    (∀ k x, ‖f k x‖≤‖x‖) ∧ ∀ x y,Tendsto (fun k => dist (f k x) (f k y)) atTop (𝓝 (dist x y))

theorem sections_compact_obstruction [CompleteSpace X] (hX : EuclideanSections X) :
    ∃ K : Set X, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) := by
  choose f contract limit using hX
  let p (n : ℕ) := euclid (m:=(blockData n).m) (blockData n).s
  let a := hWeights
  let q (n k : ℕ) (i : Index n) := f _ _ k (p n i)
  have L (n : ℕ) : Tendsto (fun k => energy (step n) (q n k) (a n)) atTop (𝓝 (energy (step n) (p n) (a n))) := by
    unfold energy
    apply tendsto_finsetSum; intro i _
    apply tendsto_finsetSum; intro j _
    have D := limit _ _ (p n i) (p n j)
    exact (Real.continuous_exp.continuousAt.tendsto.comp ((D.const_mul (step n)).neg)).const_mul _
  have good (n : ℕ) : ∃ k, 0<energy (step n) (q n k) (a n) ∧ energy (step n) (q n k) (a n)<step n :=
    (((L n).eventually (eventually_gt_nhds (blockData n).positive)).and
      ((L n).eventually (eventually_lt_nhds (blockData n).small))).exists
  choose k pos small using good
  let W : Witnesses X := {
    dim n := Fintype.card (Index n)
    points n := q n (k n) ∘ (Fintype.equivFin (Index n)).symm
    weights n := a n ∘ (Fintype.equivFin (Index n)).symm
    unit_mass n := ((Fintype.equivFin (Index n)).symm.sum_comp (a n)).trans (blockData n).mass_one
    small_radius n i := (contract _ _ _ _).trans (by rw [euclid_norm]; exact (blockData n).radius_bound _)
    positive_energy n := by rw [energy_reindex]; exact pos _
    small_energy n := by rw [energy_reindex]; exact small _ }
  exact compact_obstruction W

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset Set
open scoped ENNReal Classical
variable {I : Type*}

abbrev HilbertCoordinates (I : Type*) := lp (fun _ : I => ℝ) 2

/-- The ellipsoid cut out by the unit ℓ² bound after division by each semiaxis. -/
def ellipsoid (a : I→ℝ) : Set (HilbertCoordinates I) :=
  {x | ∀ F : Finset I, ∑ i∈F,(x i/a i)^2 ≤ 1}

theorem ellipsoid_image {a : I→ℝ} (ha : ∀ i,0<a i) (x : HilbertCoordinates I) :
    x∈ellipsoid a ↔ ∃ y : HilbertCoordinates I, ‖y‖≤1 ∧ ∀ i, x i=a i*y i := by
  constructor
  · intro hx
    let y : HilbertCoordinates I := ⟨fun i => x i/a i, memℓp_gen' (C:=1) (fun F => by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hx F)⟩
    refine ⟨y,?_,fun i => ?_⟩
    · apply lp.norm_le_of_forall_sum_le (by norm_num) (by norm_num)
      intro F
      simpa only [y,ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,one_pow] using hx F
    · dsimp [y]; field_simp [(ha i).ne']
  · rintro ⟨y,hy,eq⟩ F
    have S : HasSum (fun i => (y i)^2) (‖y‖^2) := by
      simpa [Real.norm_eq_abs] using lp.hasSum_norm (p:=2) (by norm_num) y
    have L := S.summable.sum_le_tsum F (fun i _ => sq_nonneg (y i))
    rw [S.tsum_eq] at L
    simp only [eq,mul_div_cancel_left₀ _ (ha _).ne']
    exact L.trans (by nlinarith [norm_nonneg y])

theorem ellipsoid_closed (a : I→ℝ) : IsClosed (ellipsoid a) := by
  have E : ellipsoid a = ⋂ F : Finset I, {x : HilbertCoordinates I | (∑ i∈F,(x i/a i)^2)≤1} := by ext; simp [ellipsoid]
  rw [E]
  apply isClosed_iInter; intro F
  apply isClosed_le _ continuous_const
  apply continuous_finsetSum; intro i _
  exact (((lp.evalCLM ℝ (fun _ : I => ℝ) 2 i).continuous).div_const _).pow 2

theorem ellipsoid_convex {a : I→ℝ} (ha : ∀ i,0<a i) : Convex ℝ (ellipsoid a) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨x',bx,ex⟩ := (ellipsoid_image ha _).mp hx
  obtain ⟨y',by',ey⟩ := (ellipsoid_image ha _).mp hy
  apply (ellipsoid_image ha _).mpr
  refine ⟨u • x'+v • y',?_,fun i => ?_⟩
  · have h := norm_add_le (u • x') (v • y')
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] at h
    nlinarith only [h,huv,mul_le_mul_of_nonneg_left bx hu,mul_le_mul_of_nonneg_left by' hv]
  · change u*x i+v*y i=a i*(u*x' i+v*y' i)
    rw [ex,ey]; ring

def approximation (F : Finset I) (u : F→ℝ) : HilbertCoordinates I := ∑ i : F,u i • lp.single 2 i.1 1

theorem approximation_coord (F : Finset I) (u : F→ℝ) (i : I) :
    approximation F u i = if h : i∈F then u ⟨i,h⟩ else 0 := by
  simp only [approximation,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : i∈F
  · rw [dif_pos h, Finset.sum_eq_single (⟨i,h⟩ : F)]
    · simp
    · intro j _ ne
      have e : i≠j.val := fun eq => ne (Subtype.ext eq.symm)
      rw [lp.single_apply_ne (E:=fun _ : I => ℝ) _ _ _ e,mul_zero]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have e : i≠j.val := fun eq => h (eq ▸ j.property)
    rw [lp.single_apply_ne (E:=fun _ : I => ℝ) _ _ _ e,mul_zero]

theorem ellipsoid_compact {a : I→ℝ} (ha : ∀ i,0<a i) (ha' : ∀ i,a i≤1)
    (limit : Tendsto a cofinite (𝓝 0)) : IsCompact (ellipsoid a) := by
  apply TotallyBounded.isCompact_of_isComplete _ (ellipsoid_closed a).isComplete
  apply Metric.totallyBounded_iff.mpr
  intro e he
  have half : 0<e/2 := by linarith
  have small := limit.eventually (eventually_lt_nhds half)
  rw [Filter.eventually_cofinite] at small
  let F := small.toFinset
  have tail (i : I) (hi : i∉F) : a i≤e/2 := by
    by_contra! lt
    exact hi (small.mem_toFinset.mpr (not_lt_of_ge lt.le))
  let cube := (Set.univ : Set F).pi (fun _ => Set.Icc (-1:ℝ) 1)
  have cont : Continuous (approximation F) := by unfold approximation; fun_prop
  have compact : IsCompact (approximation F '' cube) := (isCompact_univ_pi (fun _ => isCompact_Icc)).image cont
  obtain ⟨centers,fin,cover⟩ := Metric.totallyBounded_iff.mp compact.totallyBounded (e/2) half
  refine ⟨centers,fin,?_⟩
  intro x hx
  let c (j : F) := x j.val
  have bound (i : I) : |x i/a i|≤1 := by
    have h := hx {i}; simp only [Finset.sum_singleton] at h
    nlinarith [sq_abs (x i/a i),abs_nonneg (x i/a i)]
  have cc : c∈cube := by
    intro j _
    have eq : x j.val=a j.val*(x j.val/a j.val) := by field_simp [(ha _).ne']
    have h := bound j.val
    have z : |x j.val|≤1 := by
      calc
        |x j.val| = a j.val*|x j.val/a j.val| := by conv_lhs => rw [eq,abs_mul,abs_of_pos (ha _)]
        _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h (ha j.val).le,ha' j.val]
    exact abs_le.mp z
  have near : dist x (approximation F c) ≤ e/2 := by
    rw [dist_eq_norm]
    apply lp.norm_le_of_forall_sum_le (by norm_num) half.le
    intro T
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,lp.coeFn_sub,Pi.sub_apply]
    calc
      _ ≤ ∑ i∈T,(e/2)^2*(x i/a i)^2 := by
        apply Finset.sum_le_sum; intro i _
        rw [approximation_coord]
        by_cases hi : i∈F
        · simp [hi,c]; positivity
        · simp only [dif_neg hi,sub_zero]
          have eq : (x i)^2 = (a i)^2*(x i/a i)^2 := by field_simp [(ha i).ne']
          rw [eq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i).le (tail i hi) 2) (sq_nonneg _)
      _ ≤ _ := by rw [←Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left (hx T) (sq_nonneg (e/2))
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (cover (show approximation F c∈approximation F '' cube from ⟨c,cc,rfl⟩))
  exact Set.mem_iUnion₂.mpr ⟨z,hz,by
    rw [Metric.mem_ball] at hz' ⊢
    linarith [dist_triangle x (approximation F c) z]⟩

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset Set
open scoped ENNReal
abbrev AxisIndex := (n : ℕ) × Index n
def semiaxis (i : AxisIndex) := step i.1
theorem semiaxis_pos (i : AxisIndex) : 0<semiaxis i := step_pos i.1

theorem axes_zero : Tendsto semiaxis cofinite (𝓝 0) := by
  apply step_zero.comp
  apply tendsto_atTop.mpr
  intro n; rw [Filter.eventually_cofinite]
  apply ((Finset.range n).sigma (fun k => (Finset.univ : Finset (Index k)))).finite_toSet.subset
  intro i hi; simpa using (lt_of_not_ge hi)

theorem axis_ellipsoid_compact : IsCompact (ellipsoid semiaxis) := by
  apply ellipsoid_compact (a:=semiaxis) semiaxis_pos _ axes_zero
  intro i
  unfold semiaxis step
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) i.1]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def axisMap {f : ℕ→H} (hf : Orthonormal ℝ f) : HilbertCoordinates AxisIndex →ₗᵢ[ℝ] H :=
  (hf.comp Encodable.encode Encodable.encode_injective).orthogonalFamily.linearIsometry

def hilbertEllipsoid {f : ℕ→H} (hf : Orthonormal ℝ f) := axisMap hf '' ellipsoid semiaxis
theorem hilbert_ellipsoid_compact {f : ℕ→H} (hf : Orthonormal ℝ f) : IsCompact (hilbertEllipsoid hf) :=
  axis_ellipsoid_compact.image (axisMap hf).continuous
theorem hilbert_ellipsoid_convex {f : ℕ→H} (hf : Orthonormal ℝ f) : Convex ℝ (hilbertEllipsoid hf) :=
  (ellipsoid_convex (a:=semiaxis) semiaxis_pos).linear_image (axisMap hf).toLinearMap
theorem hilbert_ellipsoid_zero {f : ℕ→H} (hf : Orthonormal ℝ f) : 0∈hilbertEllipsoid hf :=
  ⟨0,fun F => by simp,(axisMap hf).map_zero⟩

theorem basis_in_ellipsoid (i : AxisIndex) {y : ℝ} (hy : |y|≤semiaxis i) :
    (lp.single 2 i y : HilbertCoordinates AxisIndex)∈ellipsoid semiaxis := by
  apply (ellipsoid_image (a:=semiaxis) semiaxis_pos _).2
  refine ⟨lp.single 2 i (y/semiaxis i),?_,?_⟩
  · rw [lp.norm_single (by norm_num),Real.norm_eq_abs,abs_div,abs_of_pos (semiaxis_pos i),div_le_one (semiaxis_pos i)]
    exact hy
  · intro j
    by_cases eq : j=i
    · subst j; rw [lp.single_apply_self,lp.single_apply_self]; field_simp [(semiaxis_pos i).ne']
    · simp only [lp.single_apply_ne (E:=fun _ : AxisIndex => ℝ) _ _ _ eq,mul_zero]

theorem housing_in_ellipsoid {f : ℕ→H} (hf : Orthonormal ℝ f) : housing (hilbertWitness hf)⊆hilbertEllipsoid hf := by
  apply closure_minimal _ (hilbert_ellipsoid_compact hf).isClosed
  apply convexHull_min _ (hilbert_ellipsoid_convex hf)
  rintro x (rfl|⟨⟨n,j⟩,rfl⟩)
  · exact hilbert_ellipsoid_zero hf
  · let i : Index n := (Fintype.equivFin _).symm j
    let y := sqrt ((blockData n).s i.1)
    let k : AxisIndex := ⟨n,i⟩
    refine ⟨lp.single 2 k y,basis_in_ellipsoid k (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact (blockData n).radius_bound _),?_⟩
    rw [axisMap,OrthogonalFamily.linearIsometry_apply_single,LinearIsometry.toSpanSingleton_apply]
    rfl

theorem ellipsoid_unbounded (hH : ¬FiniteDimensional ℝ H) :
    ∃ (f : ℕ→H) (hf : Orthonormal ℝ f), IsCompact (hilbertEllipsoid hf) ∧ Convex ℝ (hilbertEllipsoid hf) ∧
      0∈hilbertEllipsoid hf ∧ ∀ t>0, ¬BddAbove (ratios (hilbertEllipsoid hf) t) := by
  obtain ⟨f,hf⟩ := orthogonal_axes hH
  refine ⟨f,hf,hilbert_ellipsoid_compact hf,hilbert_ellipsoid_convex hf,hilbert_ellipsoid_zero hf,?_⟩
  intro t ht bounded
  apply housing_unbounded (hilbertWitness hf) ht
  apply bounded.mono
  rintro r ⟨m,p,a,hp,hm,he,hr⟩
  exact ⟨m,p,a,fun i => housing_in_ellipsoid hf (hp i),hm,he,hr⟩

/-- In an infinite-dimensional real Hilbert space, the compact obstruction can be the
isometric image of a diagonal ellipsoid with positive semiaxes tending to zero. -/
theorem hilbert_ellipsoid_exists (hH : ¬FiniteDimensional ℝ H) :
    ∃ (ι : Type) (a : ι→ℝ) (U : HilbertCoordinates ι →ₗᵢ[ℝ] H) (K : Set H),
      (∀ i,0<a i) ∧ Tendsto a cofinite (𝓝 0) ∧ K=U '' ellipsoid a ∧
      (∀ x, x∈ellipsoid a ↔ ∃ y : HilbertCoordinates ι, ‖y‖≤1 ∧ ∀ i, x i=a i*y i) ∧
      IsCompact K ∧ Convex ℝ K ∧ 0∈K ∧ ∀ t>0, ¬BddAbove (ratios K t) := by
  obtain ⟨f,hf,comp,conv,zero,inf⟩ := ellipsoid_unbounded hH
  exact ⟨AxisIndex,semiaxis,axisMap hf,hilbertEllipsoid hf,semiaxis_pos,axes_zero,rfl,ellipsoid_image semiaxis_pos,
    comp,conv,zero,inf⟩

end BanachMagnitude
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
def scaleConst (d : ℕ) := (4*Real.pi)^((d:ℝ)/2)
def C (d : ℕ) := scaleConst d * Real.Gamma ((d+1:ℝ)/2)/Real.sqrt Real.pi
def base {d : ℕ} (ξ : V d) := 1+4*Real.pi^2*‖ξ‖^2
def w {d : ℕ} (ξ : V d) := C d*(base ξ)^(-((d+1:ℝ)/2))
theorem base_pos {d} (ξ : V d) : 0<base ξ := by unfold base;positivity
theorem C_pos (d : ℕ) : 0<C d := by
  unfold C scaleConst
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))) (Real.sqrt_pos.mpr Real.pi_pos)
theorem w_pos {d} (ξ : V d) : 0<w ξ := mul_pos (C_pos _) (Real.rpow_pos_of_pos (base_pos _) _)
theorem C_five : C 5=64*Real.pi^2 := by
  have h : scaleConst 5=(4*Real.pi)^2*(2*Real.sqrt Real.pi) := by
    unfold scaleConst
    rw [show ((5:ℕ):ℝ)/2=2+1/2 by norm_num,Real.rpow_add (by positivity),←Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity)]
    norm_num
  rw [C,h,show (((5:ℕ):ℝ)+1)/2=3 by norm_num,show Real.Gamma 3=2 by simpa using Real.Gamma_nat_eq_factorial 2]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'];ring
theorem C_four : C 4=12*Real.pi^2 := by
  have g : Real.Gamma ((4+1:ℝ)/2)=(3/2)*(1/2)*Real.sqrt Real.pi := by
    rw [show (4+1:ℝ)/2=((1/2)+1)+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
  rw [C,show (((4:ℕ):ℝ)+1)/2=(4+1:ℝ)/2 by norm_num,g]
  unfold scaleConst
  rw [show ((4:ℕ):ℝ)/2=2 by norm_num,Real.rpow_two];field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'];ring

def phase {d} (x ξ : V d) := Complex.exp ((2*Real.pi*⟪ξ,x⟫_ℝ:ℝ)*Complex.I)
theorem phase_norm {d} (x ξ : V d) : ‖phase x ξ‖=1 := by simp [phase,Complex.norm_exp]
theorem phase_zero {d} (ξ : V d) : phase 0 ξ=1 := by simp [phase]
theorem phase_sub {d} (x y ξ : V d) : phase (x-y) ξ=phase x ξ*conj (phase y ξ) := by
  simp only [phase,inner_sub_right,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1;push_cast;ring

theorem gauss_int {d : ℕ} {b : ℝ} (hb : 0<b) :
    Integrable (fun ξ : V d => Real.exp (-b*‖ξ‖^2)) := by
  have hh := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=V d) (b:=(b:ℂ))
    (show 0<(b:ℂ).re from hb) 0 (0 : V d)
  simpa [Complex.norm_exp,←Complex.ofReal_pow] using hh.norm
theorem gauss_value {d : ℕ} {b : ℝ} (hb : 0<b) :
    (∫ ξ : V d,Real.exp (-b*‖ξ‖^2)) = (Real.pi/b)^((d:ℝ)/2) := by
  simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=V d) hb
theorem gauss_char {d : ℕ} (x : V d) {b : ℝ} (hb : 0<b) :
    (∫ ξ : V d,(Real.exp (-b*‖ξ‖^2):ℂ)*phase x ξ) =
      (((Real.pi/b)^((d:ℝ)/2)*Real.exp (-Real.pi^2*‖x‖^2/b):ℝ):ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V:=V d) (b:=(b:ℂ)) (show 0<(b:ℂ).re from hb) (-x)
  rw [Real.fourier_eq'] at h
  simp only [norm_neg,inner_neg_right,smul_eq_mul,finrank_euclideanSpace_fin] at h
  rw [Complex.ofReal_mul,Complex.ofReal_cpow (by positivity),Complex.ofReal_exp]
  push_cast
  convert h using 1
  apply integral_congr_ae; filter_upwards with ξ
  unfold phase
  rw [mul_comm,show (-2*Real.pi * -⟪ξ,x⟫_ℝ) = 2*Real.pi*⟪ξ,x⟫_ℝ by ring]

def beta (t : ℝ) := 4*Real.pi^2*t^2
def amp (d : ℕ) (t : ℝ) := 2/Real.sqrt Real.pi*scaleConst d*t^d*Real.exp (-t^2)
def joint {d} (t : ℝ) (ξ : V d) := 2/Real.sqrt Real.pi*scaleConst d*t^d*Real.exp (-(base ξ)*t^2)
theorem beta_pos {t : ℝ} (ht : 0<t) : 0<beta t := by unfold beta;positivity
theorem joint_pos {d} {t : ℝ} (ht : 0<t) (ξ : V d) : 0<joint t ξ := by unfold joint scaleConst;positivity
theorem joint_split {d} (t : ℝ) (ξ : V d) : joint t ξ=amp d t*Real.exp (-(beta t)*‖ξ‖^2) := by
  unfold joint amp beta base
  rw [mul_assoc _ (Real.exp _) _,←Real.exp_add];congr 2;ring
theorem amp_cancel (d : ℕ) {t : ℝ} (ht : 0<t) :
    amp d t*(Real.pi/beta t)^((d:ℝ)/2)=2/Real.sqrt Real.pi*Real.exp (-t^2) := by
  have P : t^d=(t^2)^((d:ℝ)/2) := by
    rw [←Real.rpow_natCast t 2,←Real.rpow_mul ht.le]
    simp only [Nat.cast_ofNat];rw [show (2:ℝ)*((d:ℝ)/2)=d by ring,Real.rpow_natCast]
  have base_id : (4*Real.pi)*t^2*(Real.pi/beta t)=1 := by
    unfold beta;field_simp [Real.pi_pos.ne',ht.ne']
  have eq : scaleConst d*t^d*(Real.pi/beta t)^((d:ℝ)/2)=1 := by
    rw [scaleConst,P,←Real.mul_rpow (by positivity) (sq_nonneg _),←Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le (beta_pos ht).le),base_id,Real.one_rpow]
  unfold amp;linear_combination (2/Real.sqrt Real.pi*Real.exp (-t^2))*eq
theorem joint_tslice {d} (ξ : V d) : (∫ t in Ioi (0:ℝ),joint t ξ)=w ξ := by
  unfold joint w C
  have eq := _root_.integral_rpow_mul_exp_neg_mul_rpow (p:=(2:ℝ)) (q:=(d:ℝ)) (by norm_num)
    (by linarith [(Nat.cast_nonneg d : (0:ℝ)≤d)]) (base_pos ξ)
  simp only [Real.rpow_two,Real.rpow_natCast] at eq
  simp_rw [mul_assoc (2/Real.sqrt Real.pi*scaleConst d),integral_const_mul,eq]
  rw [show -((d:ℝ)+1)/2=-(((d:ℝ)+1)/2) by ring];ring
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate
abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi 0)
theorem joint_slice (d : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ ξ : V d,joint t ξ)=2/Real.sqrt Real.pi*Real.exp (-t^2) := by
  simp_rw [joint_split]
  rw [integral_const_mul,gauss_value (beta_pos ht),amp_cancel _ ht]
theorem joint_int (d : ℕ) : Integrable (fun p : ℝ × V d => joint p.1 p.2) (positiveRay.prod volume) := by
  apply (integrable_prod_iff (by unfold joint base;fun_prop)).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    simpa only [joint_split] using (gauss_int (d:=d) (beta_pos ht)).const_mul (amp d t)
  · have h : Integrable (fun t => 2/Real.sqrt Real.pi*Real.exp (-t^2)) positiveRay := by
      change IntegrableOn _ (Ioi (0:ℝ)) volume
      simpa using ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).const_mul (2/Real.sqrt Real.pi)).integrableOn (s:=Ioi 0)
    apply h.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [←joint_slice d ht]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => (Real.norm_of_nonneg (joint_pos ht ξ).le).symm
theorem w_int (d : ℕ) : Integrable (w : V d→ℝ) := by
  have h := (joint_int d).integral_prod_right
  exact h.congr (ae_of_all _ fun ξ => joint_tslice ξ)

theorem complex_slice {d : ℕ} (x : V d) {t : ℝ} (ht : 0<t) :
    (∫ ξ : V d,(joint t ξ:ℂ)*phase x ξ) =
      ((2/Real.sqrt Real.pi*(BanachMagnitude.gaussian t*Real.exp (-(‖x‖^2*BanachMagnitude.rate 1 t))):ℝ):ℂ) := by
  have split (ξ : V d) : (joint t ξ:ℂ)*phase x ξ=(amp d t:ℂ)*((Real.exp (-(beta t)*‖ξ‖^2):ℂ)*phase x ξ) := by
    rw [joint_split,Complex.ofReal_mul,mul_assoc]
  simp_rw [split]
  rw [integral_const_mul,gauss_char x (beta_pos ht),←Complex.ofReal_mul]
  congr 1
  rw [←mul_assoc,amp_cancel _ ht,BanachMagnitude.gaussian,BanachMagnitude.rate]
  have eq : -Real.pi^2*‖x‖^2/beta t=-(‖x‖^2*(1/(2*t))^2) := by
    unfold beta;field_simp [Real.pi_pos.ne',ht.ne'];ring
  rw [eq];ring

/-- The real radial Laplace kernel is exactly the characteristic transform of the
specified normalized Euclidean Bessel density, in Mathlib's 2π convention. -/
theorem kernel_fourier {d : ℕ} (x : V d) :
    (∫ ξ : V d,(w ξ:ℂ)*phase x ξ)=(Real.exp (-‖x‖):ℂ) := by
  let F := fun p : ℝ × V d => (joint p.1 p.2:ℂ)*phase x p.2
  have hF : Integrable F (positiveRay.prod volume) := by
    apply (joint_int d).norm.mono' (by unfold F joint base phase;fun_prop)
    exact ae_of_all _ (fun p => by simp [F,norm_mul,phase_norm,Real.norm_eq_abs])
  have fub := (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  have L (ξ : V d) : (∫ t,(F (t,ξ)) ∂positiveRay)=(w ξ:ℂ)*phase x ξ := by
    simp [F,integral_mul_const,integral_complex_ofReal,joint_tslice,positiveRay]
  simp_rw [L] at fub
  rw [fub]
  calc
    _ = ∫ t in Ioi (0:ℝ),((2/Real.sqrt Real.pi*(BanachMagnitude.gaussian t*Real.exp (-(‖x‖^2*BanachMagnitude.rate 1 t))):ℝ):ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      exact complex_slice x ht
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,BanachMagnitude.levy_laplace (by norm_num : (0:ℝ)<1) (sq_nonneg ‖x‖),
        Real.sqrt_sq (norm_nonneg _),one_mul]
      congr 1;field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
theorem w_total (d : ℕ) : (∫ ξ : V d,w ξ)=1 := by
  have eq := kernel_fourier (0:V d)
  simp only [phase_zero,mul_one,norm_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,integral_complex_ofReal] at eq
  exact_mod_cast eq
end BoxFourier
end

section
namespace FirstMagnitude
open Matrix Finset Filter Set Topology
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schur_exponential (H : Matrix ι ι ℝ) (hH : H.PosSemidef) :
    (Matrix.of fun i j => Real.exp (H i j)-1).PosSemidef := by
  let P (r : ℝ) (k : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (1+r*H i j)^k-1
  have powers (r : ℝ) (hr : 0≤r) (k : ℕ) : (P r k).PosSemidef := by
    induction k with
    | zero =>
      have eq : P r 0=0 := by ext;simp [P]
      rw [eq]
      exact .zero
    | succ k ih =>
      have step : P r (k+1)=P r k+r • H+(P r k ⊙ (r • H)) := by
        ext i j
        simp [P,pow_succ,Matrix.hadamard_apply]
        ring
      rw [step]
      exact (ih.add (hH.smul hr)).add (ih.hadamard (hH.smul hr))
  apply Matrix.posSemidef_is_closed.mem_of_tendsto (f:=fun n : ℕ => P (n:ℝ)⁻¹ n) (b:=atTop) _ (.of_forall fun n => powers _ (by positivity) n)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [P,div_eq_mul_inv,mul_comm] using (Real.tendsto_one_add_div_pow_exp (H i j)).sub_const 1

variable {X : Type*} [PseudoMetricSpace X]
def energy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ i,∑ j,a i*a j*K i j
def energyBound (S : Set X) (C : ℝ) := ∀ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) →
    energy (fun i j => dist (p i) (p j)) a≤C*(∑ i,a i)^2
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹}
def magnitude (S : Set X) (t : ℝ) := sSup (ratios S t)

theorem energy_quad (M : Matrix ι ι ℝ) (a : ι→ℝ) : energy M a=a ⬝ᵥ (M *ᵥ a) := by
  simp only [energy,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem energy_constant (c : ℝ) (a : ι→ℝ) : energy (fun _ _ => c) a=c*(∑ i,a i)^2 := by
  unfold energy
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem energy_scale_sub (K L : ι→ι→ℝ) (r : ℝ) (a : ι→ℝ) :
    energy (fun i j => r*K i j-L i j) a=r*energy K a-energy L a := by
  simp only [energy,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem exponential_bound {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t)
    {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hS : ∀ i,p i∈S) :
    (∑ i,a i)^2 ≤ Real.exp (t*C)*energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C-dist (p i) (p j)
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,dist_comm]
    · intro w
      rw [star_trivial,←energy_quad]
      have eq := energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) (fun i j => dist (p i) (p j)) C w
      simp only [energy_constant,one_mul,mul_one] at eq
      change 0 ≤ energy (fun i j => C-dist (p i) (p j)) w
      rw [eq]
      linarith only [hC n p w hS]
  have h := (schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0≤energy (fun i j => Real.exp (t*(C-dist (p i) (p j)))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,Real.exp_add] at h
  have eq := energy_scale_sub (fun i j => Real.exp (-(t*dist (p i) (p j)))) (fun _ _ => 1) (Real.exp (t*C)) a
  simp only [energy_constant,one_mul] at eq
  simp only [←sub_eq_add_neg] at h
  linarith only [eq,h]

theorem magnitude_upper {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t) :
    magnitude S t ≤ Real.exp (t*C) := by
  apply csSup_le (s:=ratios S t) ⟨0,Or.inl rfl⟩
  rintro x (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (Real.exp_pos _).le
  · have hi := exponential_bound hC ht p a hp
    rw [hm,one_pow] at hi
    rwa [inv_eq_one_div,div_le_iff₀ he]

end FirstMagnitude
end

section
namespace BoxFourier
open Set Finset Submodule
open scoped InnerProductSpace Topology
variable {X H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def interpolate (φ : X→H) (S : Set X) (v : H) := ∀ x∈S,⟪v,φ x⟫_ℝ=1
def finiteField {n : ℕ} (φ : X→H) (p : Fin n→X) (a : Fin n→ℝ) := ∑ i,a i • φ (p i)
theorem feature_energy (φ : X→H) (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {n : ℕ}
    (p : Fin n→X) (a : Fin n→ℝ) :
    FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) a=‖finiteField φ p a‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [finiteField,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,K,FirstMagnitude.energy,one_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [dist_comm (p j) (p i)];ring
theorem eval_field {φ : X→H} {S : Set X} {v : H} (hi : interpolate φ S v)
    {n : ℕ} {p : Fin n→X} (hp : ∀ i,p i∈S) (a : Fin n→ℝ) :
    ⟪v,finiteField φ p a⟫_ℝ=∑ i,a i := by
  simp [finiteField,inner_sum,real_inner_smul_right,fun i => hi _ (hp i)]
theorem ratio_upper {φ : X→H} (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {S : Set X} {v : H}
    (hi : interpolate φ S v) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤‖v‖^2 := by
  rcases hr with rfl|⟨n,p,a,hp,hs,he,rfl⟩
  · positivity
  rw [feature_energy φ K] at he ⊢
  apply (inv_le_iff_one_le_mul₀ he).mpr
  have h := real_inner_le_norm v (finiteField φ p a)
  rw [eval_field hi hp a,hs] at h
  nlinarith [mul_self_le_mul_self zero_le_one h]

theorem field_span {φ : X→H} {S : Set X} {q : H}
    (hq : q∈Submodule.span ℝ (Set.range (fun x : S => φ x))) :
    ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) ∧ finiteField φ p a=q := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let e := (Fintype.equivFin c.support).symm
  refine ⟨Fintype.card c.support,fun i => ((e i).val:S).val,fun i => c (e i).val,
    fun i => (e i).val.property,?_⟩
  unfold finiteField
  rw [←hc,Finsupp.sum]
  exact (e.sum_comp (fun j : c.support => c j.val • φ (j.val : X))).trans (by simpa only [Finset.attach_eq_univ] using Finset.sum_attach c.support (fun j : S => c j • φ j))

theorem magnitude_minimizer [CompleteSpace H] {S : Set X} (φ : X→H)
    (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) (nonempty : ∃ v,interpolate φ S v) :
    ∃ v : H,interpolate φ S v ∧ FirstMagnitude.magnitude S 1=‖v‖^2 ∧
      ∀ u : H,interpolate φ S u → ‖v‖^2≤‖u‖^2 := by
  classical
  obtain ⟨u,iu⟩ := nonempty
  let P := Submodule.span ℝ (Set.range (fun x : S => φ x))
  let W := P.topologicalClosure
  have : CompleteSpace W := P.isClosed_topologicalClosure.completeSpace_coe
  let v := W.starProjection u
  have hproj := W.sub_starProjection_mem_orthogonal u
  have hv : interpolate φ S v := by
    intro x hx
    have mp : φ x∈P := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    have h := hproj _ (P.le_topologicalClosure mp)
    rw [inner_sub_right] at h
    have a := iu x hx
    have e₁ := real_inner_comm (φ x) u
    have e₂ := real_inner_comm (φ x) v
    change ⟪φ x,u⟫_ℝ-⟪φ x,v⟫_ℝ=0 at h
    linarith
  have bnd : BddAbove (FirstMagnitude.ratios S 1) := ⟨_,fun _ h => ratio_upper K iu h⟩
  let M := FirstMagnitude.magnitude S 1
  have Mnn : 0≤M := le_csSup bnd (Or.inl rfl : (0:ℝ)∈FirstMagnitude.ratios S 1)
  have allField {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hp : ∀ i,p i∈S) :
      ⟪v,finiteField φ p a⟫_ℝ^2≤M*‖finiteField φ p a‖^2 := by
    let A := ∑ i,a i
    rw [eval_field hv hp]
    change A^2≤_
    by_cases az : A=0
    · rw [az,zero_pow (by decide : 2≠0)];exact mul_nonneg Mnn (sq_nonneg _)
    let f := finiteField φ p a
    have ne : f≠0 := by intro eq; apply az;change (∑ i,a i)=0;rw [←eval_field hv hp,show finiteField φ p a=0 from eq,inner_zero_right]
    let c := fun i => A⁻¹*a i
    have cn : ∑ i,c i=1 := by rw [show (∑ i,c i)=A⁻¹*A from (Finset.mul_sum ..).symm,inv_mul_cancel₀ az]
    have scale : finiteField φ p c=A⁻¹ • f := by
      simp only [c,f,finiteField,Finset.smul_sum,smul_smul]
    have en : FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) c =
        ‖f‖^2/A^2 := by
      rw [feature_energy φ K,scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow];ring
    have pos : 0<‖f‖^2/A^2 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr ne)) (sq_pos_of_ne_zero az)
    have test : (‖f‖^2/A^2)⁻¹∈FirstMagnitude.ratios S 1 := Or.inr ⟨n,p,c,hp,cn,en.trans_gt pos,congrArg Inv.inv en.symm⟩
    have le := le_csSup bnd test
    change _≤M at le
    rw [inv_div,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ne))] at le
    exact le
  have D : IsClosed {q : H | ⟪v,q⟫_ℝ^2≤M*‖q‖^2} := isClosed_le (by fun_prop) (by fun_prop)
  have inc : (P:Set H) ⊆ {q : H | ⟪v,q⟫_ℝ^2≤M*‖q‖^2} := by
    intro q hq;obtain ⟨n,p,a,hp,eq⟩ := field_span hq
    rw [←eq];exact allField p a hp
  have main := (closure_minimal inc D) (show v∈closure (P:Set H) from W.starProjection_apply_mem u)
  change ⟪v,v⟫_ℝ^2≤M*‖v‖^2 at main
  rw [real_inner_self_eq_norm_sq] at main
  have lower : ‖v‖^2≤M := by nlinarith [sq_nonneg (‖v‖^2-M)]
  have upper (z : H) (hz : interpolate φ S z) : M≤‖z‖^2 :=
    csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => ratio_upper K hz h)
  exact ⟨v,hv,le_antisymm (upper v hv) lower,fun z hz => lower.trans (upper z hz)⟩
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (V d))
def kernelVec {d} (x ξ : V d) := (Real.sqrt (w ξ):ℂ)*conj (phase x ξ)
theorem kernelVec_sq {d} (x ξ : V d) : ‖kernelVec x ξ‖^2=w ξ := by
  rw [kernelVec,norm_mul,Complex.norm_conj,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le]
@[fun_prop] theorem w_measurable (d : ℕ) : Measurable (w (d:=d)) := by
  unfold w base
  fun_prop
@[fun_prop] theorem phase_measurable {d} (x : V d) : Measurable (phase x) := by
  unfold phase
  fun_prop
theorem kernelVec_L2 {d} (x : V d) : MemLp (kernelVec x) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; unfold kernelVec; fun_prop)]
  simpa only [kernelVec_sq] using w_int d
def feature {d} (x : V d) : H d := (kernelVec_L2 x).toLp _
theorem feature_ae {d} (x : V d) : feature x =ᵐ[volume] kernelVec x := (kernelVec_L2 x).coeFn_toLp

theorem weighted_char_int {d} (x : V d) : Integrable (fun ξ : V d => (w ξ:ℂ)*phase x ξ) := by
  apply (w_int d).norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
theorem feature_inner {d} (x y : V d) : ⟪feature x,feature y⟫_ℝ=Real.exp (-dist x y) := by
  rw [MeasureTheory.L2.inner_def]
  have eq := congrArg Complex.re (kernel_fourier (x-y))
  change (RCLike.re (∫ ξ : V d,(w ξ:ℂ)*phase (x-y) ξ):ℝ)=_ at eq
  rw [←integral_re (weighted_char_int (x-y))] at eq
  rw [dist_eq_norm];refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards [feature_ae x,feature_ae y] with ξ hx hy
  rw [hx,hy,phase_sub]
  change (kernelVec y ξ*conj (kernelVec x ξ)).re=_
  unfold kernelVec
  have sq := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (w_pos ξ).le)
  push_cast at sq
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  change (_:ℂ).re=(_ : ℂ).re
  congr 1
  linear_combination (phase x ξ*conj (phase y ξ))*sq

def spectrumVec {d} (f : V d→ℂ) (ξ : V d) := f ξ/(Real.sqrt (w ξ):ℂ)
def FourierEnergy {d} (f : V d→ℂ) := ∫ ξ : V d,‖f ξ‖^2/w ξ
theorem spectrum_sq {d} (f : V d→ℂ) (ξ : V d) : ‖spectrumVec f ξ‖^2=‖f ξ‖^2/w ξ := by
  simp [spectrumVec,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos ξ).le]
theorem vec_norm {d} {f : V d→ℂ} (hf : MemLp (spectrumVec f) 2) :
    ‖hf.toLp _‖^2=FourierEnergy f := by
  rw [←@real_inner_self_eq_norm_sq (H d) _ _ _,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ξ eq
  rw [eq,real_inner_self_eq_norm_sq,spectrum_sq]

theorem vec_eval {d} {f : V d→ℂ} (hi : Integrable f) (hf : MemLp (spectrumVec f) 2) (x : V d) :
    ⟪hf.toLp _,feature x⟫_ℝ=(𝓕⁻ f x).re := by
  rw [real_inner_comm,MeasureTheory.L2.inner_def,Real.fourierInv_eq']
  have hh : Integrable (fun ξ : V d => phase x ξ*f ξ) := by
    apply hi.norm.mono' ((by unfold phase;fun_prop : Measurable (phase x)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
  change _=RCLike.re (∫ ξ : V d,phase x ξ*f ξ)
  rw [←integral_re hh]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,feature_ae x] with ξ eq he
  rw [eq,he]
  change (spectrumVec f ξ*conj (kernelVec x ξ)).re=(phase x ξ*f ξ).re
  unfold spectrumVec kernelVec
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  congr 1;field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']

theorem spectral_ratio {d} {S : Set (V d)} {f : V d→ℂ} (hi : Integrable f)
    (hf : MemLp (spectrumVec f) 2) (onS : ∀ x∈S,(𝓕⁻ f x).re=1)
    {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤FourierEnergy f :=
  (ratio_upper feature_inner (fun x hx => (vec_eval hi hf x).trans (onS x hx)) hr).trans_eq (vec_norm hf)

theorem spectral_minimizer {d} (S : Set (V d)) (nonempty : ∃ v : H d,interpolate feature S v) :
    ∃ v : H d,interpolate feature S v ∧ FirstMagnitude.magnitude S 1=‖v‖^2 ∧
      ∀ u : H d,interpolate feature S u → ‖v‖^2≤‖u‖^2 :=
  magnitude_minimizer feature feature_inner nonempty
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
theorem base_growth (d : ℕ) (r : ℝ) : (fun ξ : V d => (base ξ)^r).HasTemperateGrowth := by
  have h₁ := Function.hasTemperateGrowth_one_add_norm_sq_rpow (V d) r
  have h₂ : (fun ξ : V d => (2*Real.pi) • ξ).HasTemperateGrowth := by fun_prop
  have h := h₁.comp h₂
  convert h using 1
  ext ξ
  change (base ξ)^r=(1+‖(2*Real.pi) • ξ‖^2)^r
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  unfold base;congr 1;ring
theorem sqrt_weight {d} (ξ : V d) :
    Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4)=Real.sqrt (C d) := by
  have sq : (Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4))^2=C d := by
    rw [mul_pow,Real.sq_sqrt (w_pos ξ).le,←Real.rpow_natCast ((base ξ)^((d+1:ℝ)/4)) 2,
      ←Real.rpow_mul (base_pos ξ).le,w,mul_assoc,←Real.rpow_add (base_pos ξ)]
    norm_num;ring_nf
    simp
  nlinarith [Real.sq_sqrt (C_pos d).le,Real.sqrt_nonneg (C d),
    mul_pos (Real.sqrt_pos.mpr (w_pos ξ)) (Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4))]
theorem schwartz_spectrum {d} (g : SchwartzMap (V d) ℂ) : MemLp (spectrumVec (g : V d→ℂ)) 2 := by
  let m := fun ξ : V d => (base ξ)^((d+1:ℝ)/4)
  let G := SchwartzMap.smulLeftCLM ℂ m g
  have ht : m.HasTemperateGrowth := base_growth _ _
  have h := (G.memLp 2 volume).const_smul ((Real.sqrt (C d))⁻¹)
  apply (memLp_congr_ae (ae_of_all _ fun ξ => ?_)).mp h
  rw [Pi.smul_apply]
  change (Real.sqrt (C d))⁻¹ • ((SchwartzMap.smulLeftCLM ℂ m g) ξ)=_
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  unfold spectrumVec
  simp only [Complex.real_smul,Complex.ofReal_inv]
  have id := congrArg (fun z : ℝ => (z:ℂ)) (sqrt_weight ξ)
  push_cast at id
  change (↑(Real.sqrt (C d)))⁻¹*((m ξ:ℂ)*g ξ)=g ξ/(Real.sqrt (w ξ):ℂ)
  rw [←id];field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4)).ne']
  ring
theorem energy_explicit {d} (f : V d→ℂ) : FourierEnergy f =
    (∫ ξ : V d,(base ξ)^((d+1:ℝ)/2)*‖f ξ‖^2)/C d := by
  rw [←integral_div]
  apply integral_congr_ae;filter_upwards with ξ
  rw [w,Real.rpow_neg (base_pos ξ).le]
  field_simp [(C_pos d).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/2)).ne']
theorem schwartz_ratio_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ)
    (onS : ∀ x∈S,g x=1) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) :
    r ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d := by
  let f := 𝓕 g
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  have bound := spectral_ratio (S:=S) f.integrable (schwartz_spectrum f)
    (fun x hx => show (𝓕⁻ (f : V d→ℂ) x).re=1 from by rw [show (𝓕⁻ (f : V d→ℂ) x)=g x from congrFun inv x,onS x hx];rfl) hr
  exact bound.trans_eq (energy_explicit _)
theorem schwartz_bddAbove {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ) (onS : ∀ x∈S,g x=1) :
    BddAbove (FirstMagnitude.ratios S 1) := ⟨_,fun _ h => schwartz_ratio_upper g onS h⟩
theorem schwartz_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ) (onS : ∀ x∈S,g x=1) :
    FirstMagnitude.magnitude S 1 ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d :=
  csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => schwartz_ratio_upper g onS h)
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set SchwartzMap FourierTransform
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap TemperedDistribution ContDiff
theorem fourier_l2_ae {d} (f : V d→ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 f := by
  let F := 𝓕 (h₂.toLp f)
  have ht : ∀ g : SchwartzMap (V d) ℂ, ∫ x, g x • F x = ∫ x, g x • (𝓕 f x) := by
    intro g
    have eq := congrArg (fun T : 𝓢'(V d, ℂ) => T g)
      (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
    simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at eq
    change (∫ x, (𝓕 g) x • (h₂.toLp f) x) = ∫ x, g x • F x at eq
    rw [←eq]
    calc
      _ = ∫ x, (𝓕 g) x • f x := by apply integral_congr_ae;filter_upwards [h₂.coeFn_toLp] with x hx;rw [hx]
      _ = _ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (V d))
          continuous_fourierChar continuous_inner g.integrable h₁
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp F).locallyIntegrable (by norm_num)
  · rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h₁)];exact (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr h₁).toLp).continuous.locallyIntegrable
  · intro g hg hs
    have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
    simpa using ht (hs'.toSchwartzMap hg')
theorem classical_plancherel {d} (f : V d→ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let F := 𝓕 (h₂.toLp f)
  have ae := fourier_l2_ae f h₁ h₂
  refine ⟨(memLp_congr_ae ae).mp (Lp.memLp F),?_⟩
  have eq := congrArg (fun r : ℝ => r^2) (Lp.norm_fourier_eq (h₂.toLp f))
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at eq
  simp only [real_inner_self_eq_norm_sq] at eq
  calc
    _ = ∫ x, ‖F x‖^2 := by apply integral_congr_ae;filter_upwards [ae] with x hx;rw [←hx]
    _ = _ := eq.trans (integral_congr_ae (by filter_upwards [h₂.coeFn_toLp] with x hx;rw [hx]))
end BoxFourier
end

section
namespace BoxSobolev
open MeasureTheory Finset
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
def unit (d : ℕ) (i : Fin d) : Euclid d := EuclideanSpace.single i 1
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ordered coordinate derivative, including the value at order zero. -/
def coordinateDerivative {d j : ℕ} (u : Euclid d→F) (i : Fin j→Fin d) (x : Euclid d) : F :=
  iteratedFDeriv ℝ j u x (fun k => unit d (i k))

/-- The physical H³ energy with ordered coordinate derivatives and Lebesgue volume. -/
def physicalEnergy {d : ℕ} (u : Euclid d→F) : ℝ :=
  ∑ j∈Finset.range 4, (Nat.choose 3 j:ℝ)*∑ i : Fin j→Fin d, ∫ x, ‖coordinateDerivative u i x‖^2

end BoxSobolev
end

section
namespace BoxFourier
open MeasureTheory Real Complex Finset
def multiplier {d j : ℕ} (i : Fin j→Fin d) (ξ : V d) : ℂ :=
  ∏ k, ((2*Real.pi*ξ (i k):ℝ):ℂ)*Complex.I
theorem sum_multiplier {d j : ℕ} (ξ : V d) :
    ∑ i : Fin j→Fin d, ‖multiplier i ξ‖^2 = (4*Real.pi^2*‖ξ‖^2)^j := by
  have h (i : Fin j→Fin d) : ‖multiplier i ξ‖^2=∏ k, (2*Real.pi*ξ (i k))^2 := by
    simp [multiplier,norm_prod,norm_mul,←Finset.prod_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  simp_rw [h]
  rw [←Fintype.sum_pow (fun k : Fin d => (2*Real.pi*ξ k)^2),PiLp.norm_sq_eq_of_L2]
  congr 1
  rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro k hk
  rw [Real.norm_eq_abs,sq_abs];ring
theorem sum_weighted_multiplier {d : ℕ} (ξ : V d) (z : ℂ) :
    ∑ j∈range 4, ((3:ℕ).choose j:ℝ)*∑ i : Fin j→Fin d, ‖multiplier i ξ*z‖^2 =
    (base ξ)^3*‖z‖^2 := by
  simp_rw [norm_mul,mul_pow,←sum_mul,sum_multiplier]
  simp [sum_range_succ,Nat.choose,base];ring

def fieldEnergy (D : (j:ℕ)→(Fin j→Fin 5)→V 5→ℝ) : ℝ :=
  ∑ j∈range 4, ((3:ℕ).choose j:ℝ)*∑ i : Fin j→Fin 5, ∫ x, ‖D j i x‖^2

theorem weighted_energy {d : ℕ} (f : V d→ℂ)
    (h : ∀ j≤3, ∀ i : Fin j→Fin d, Integrable (fun ξ => ‖multiplier i ξ*f ξ‖^2)) :
    Integrable (fun ξ => (base ξ)^3*‖f ξ‖^2) ∧
    (∫ ξ, (base ξ)^3*‖f ξ‖^2) =
      ∑ j∈range 4, ((3:ℕ).choose j:ℝ)*∑ i : Fin j→Fin d, ∫ ξ, ‖multiplier i ξ*f ξ‖^2 := by
  have inner (j : ℕ) (hj : j∈range 4) := integrable_finset_sum univ (fun (i:Fin j→Fin d) _ => h j (by simp at hj;omega) i)
  have hij (j : ℕ) (hj : j∈range 4) := (inner j hj).const_mul ((3:ℕ).choose j:ℝ)
  simp_rw [←sum_weighted_multiplier]
  refine ⟨integrable_finset_sum _ (fun j hj => hij j hj),?_⟩
  rw [integral_finset_sum _ (fun j hj => hij j hj)]
  apply sum_congr rfl;intro j hj
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => h j (by simp at hj;omega) i)]
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal
def spectralDensity {d} (v : H d) (ξ : V d) : ℂ := (Real.sqrt (w ξ):ℂ)*v ξ
theorem sqrt_L2 (d : ℕ) : MemLp (fun ξ : V d => (Real.sqrt (w ξ):ℂ)) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable;fun_prop)]
  simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le] using w_int d
theorem density_integrable {d} (v : H d) : Integrable (spectralDensity v) :=
  memLp_one_iff_integrable.mp (MemLp.mul (r:=1) (sqrt_L2 d) (Lp.memLp v))
theorem spectrum_density_ae {d} (v : H d) : spectrumVec (spectralDensity v) =ᵐ[volume] v :=
  ae_of_all _ fun ξ => by unfold spectrumVec spectralDensity;field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']
theorem density_eval {d} (v : H d) (x : V d) :
    (𝓕⁻ (spectralDensity v) x).re=inner ℝ v (feature x) := by
  have e := spectrum_density_ae v
  have hf := (memLp_congr_ae e).mpr (Lp.memLp v)
  have id : hf.toLp _=v := Lp.ext (hf.coeFn_toLp.trans e)
  rw [←id] at ⊢
  simpa only [id] using (vec_eval (density_integrable v) hf x).symm
theorem fourier_weighted5 (ξ : V 5) (z : ℂ) :
    ‖z‖^2/w ξ=(base ξ)^3*‖z‖^2/C 5 := by
  rw [w,show -(((5:ℕ)+1:ℝ)/2) = -(3:ℝ) by norm_num,Real.rpow_neg (base_pos ξ).le,show (base ξ)^(3:ℝ)=(base ξ)^3 from Real.rpow_natCast _ 3]
  field_simp [(C_pos _).ne',(base_pos ξ).ne']

theorem physical_ratio {S : Set (V 5)} (u : V 5→ℝ)
    (D : (j:ℕ)→(Fin j→Fin 5)→V 5→ℝ) (uc : Continuous u) (ui : Integrable u)
    (onS : ∀ x∈S,u x=1) (Di : ∀ j≤3, ∀ i,Integrable (D j i))
    (Ds : ∀ j≤3, ∀ i,Integrable (fun x => (D j i x)^2))
    (Df : ∀ j≤3, ∀ i ξ, 𝓕 (fun x => (D j i x:ℂ)) ξ =
      multiplier i ξ*𝓕 (fun x => (u x:ℂ)) ξ)
    {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : (64*π^2)*r≤fieldEnergy D := by
  let U := fun x => (u x:ℂ)
  let f := 𝓕 U
  have u₁ : Integrable U := ui.ofReal
  have fc : Continuous f := by
    change Continuous (𝓕 U);rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr u₁)]
    exact (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr u₁).toLp).continuous
  have deriv (j : ℕ) (hj : j≤3) (i : Fin j→Fin 5) :
      Integrable (fun ξ => ‖multiplier i ξ*f ξ‖^2) ∧
        (∫ ξ, ‖multiplier i ξ*f ξ‖^2) = ∫ x,‖D j i x‖^2 := by
    have h₁ : Integrable (fun x => (D j i x:ℂ)) := (Di j hj i).ofReal
    have h₂ : MemLp (fun x => (D j i x:ℂ)) 2 := by
      rw [memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable]
      simpa [Complex.norm_real,Real.norm_eq_abs] using Ds j hj i
    obtain ⟨hp,he⟩ := classical_plancherel _ h₁ h₂
    have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
    change Integrable (fun ξ => ‖𝓕 (fun x => (D j i x:ℂ)) ξ‖^2) at hi
    simp_rw [Df j hj i] at hi he
    exact ⟨hi,by simpa only [Complex.norm_real] using he⟩
  obtain ⟨hfi,he⟩ := weighted_energy f (fun j hj i => (deriv j hj i).1)
  have hmem : MemLp (spectrumVec f) 2 := by
    rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable;unfold spectrumVec;fun_prop)]
    simp_rw [spectrum_sq,fourier_weighted5]
    exact hfi.div_const _
  have hi : Integrable f := by
    have h := memLp_one_iff_integrable.mp (MemLp.mul (r:=1) (sqrt_L2 5) hmem)
    apply h.congr (ae_of_all _ fun ξ => ?_)
    change (Real.sqrt (w ξ):ℂ)*(f ξ/(Real.sqrt (w ξ):ℂ))=f ξ
    field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']
  have inv : 𝓕⁻ f=U := (Complex.continuous_ofReal.comp uc).fourierInv_fourier_eq u₁ hi
  have bd := spectral_ratio hi hmem (fun x hx => by rw [inv];simp [U,onS x hx]) hr
  unfold FourierEnergy at bd
  simp_rw [fourier_weighted5] at bd
  rw [integral_div,div_eq_inv_mul] at bd
  have e : (∫ ξ, (base ξ)^3*‖f ξ‖^2)=fieldEnergy D := by
    rw [he,fieldEnergy]
    apply Finset.sum_congr rfl;intro j hj
    congr 1; apply Finset.sum_congr rfl;intro i _
    exact (deriv j (by simp at hj;omega) i).2
  rw [←e,←C_five]
  calc
    _ ≤ C 5*((C 5)⁻¹*(∫ ξ, (base ξ)^3*‖f ξ‖^2)) := mul_le_mul_of_nonneg_left bd (C_pos _).le
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (C_pos 5).ne',one_mul]
theorem physical_upper {S : Set (V 5)} (u : V 5→ℝ)
    (D : (j:ℕ)→(Fin j→Fin 5)→V 5→ℝ) (uc : Continuous u) (ui : Integrable u)
    (onS : ∀ x∈S,u x=1) (Di : ∀ j≤3, ∀ i,Integrable (D j i))
    (Ds : ∀ j≤3, ∀ i,Integrable (fun x => (D j i x)^2))
    (Df : ∀ j≤3, ∀ i ξ, 𝓕 (fun x => (D j i x:ℂ)) ξ =
      multiplier i ξ*𝓕 (fun x => (u x:ℂ)) ξ) :
    64*π^2*FirstMagnitude.magnitude S 1≤fieldEnergy D := by
  rw [mul_comm,←le_div_iff₀ (by positivity : 0<64*π^2)]
  apply csSup_le (s:=FirstMagnitude.ratios S 1) ⟨0, Or.inl rfl⟩;intro r hr
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact physical_ratio u D uc ui onS Di Ds Df hr
end BoxFourier
end

section
namespace BoxSlice
open scoped ContDiff
open MeasureTheory Set BoxSobolev Finset
abbrev Axis := Fin 5
abbrev V := Euclid 5
abbrev Base := Fin 4→ℝ
def box (a b : Axis→ℝ) : Set V := {x|∀k,x k∈Icc (a k) (b k)}
def erodeLow (a : Axis→ℝ) (δ : ℝ) := fun k=>a k+δ
def erodeHigh (b : Axis→ℝ) (δ : ℝ) := fun k=>b k-δ

theorem subtract_ball {a b : Axis→ℝ} {x y : V} {δ : ℝ}
    (hx : x∈box (erodeLow a δ) (erodeHigh b δ)) (hy : ‖y‖≤δ) : x-y∈box a b := by
  intro i
  have h : |y i|≤δ := (PiLp.norm_apply_le y i).trans hy
  obtain ⟨lo,hi⟩:=abs_le.mp h
  obtain ⟨l,r⟩:=hx i
  change a i+δ≤x i at l
  change x i≤b i-δ at r
  change a i≤x i-y i ∧ x i-y i≤b i
  constructor <;> linarith

theorem mollified_plateau {𝕜 : Type*} [RCLike 𝕜] {a b : Axis→ℝ} {δ : ℝ}
    {η p : V→𝕜} (mass : (∫y,η y)=1) (supp : ∀ y,η y≠0→‖y‖≤δ)
    (hu : ∀ z∈box a b,p z=1) {x : V} (hx : x∈box (erodeLow a δ) (erodeHigh b δ)) :
    (∫ y,η y*p (x-y))=1 := by
  rw [←mass];apply integral_congr_ae
  filter_upwards with y
  by_cases hy : η y=0
  · simp [hy]
  · simp [hu _ (subtract_ball hx (supp y hy))]

def insert (k : Axis) (y : Base) (s : ℝ) : V := WithLp.toLp 2 (k.insertNth s y)

theorem insert_linear (k : Axis) (y : Base) (s : ℝ) :
    insert k y s=insert k y 0+s • unit 5 k := by
  ext i
  refine Fin.succAboveCases k ?_ (fun r=>?_) i <;> simp [insert,unit,PiLp.single_apply]

theorem plane_integral (k : Axis) {g : V→ℝ} (hg : Integrable g) :
    (∫x,g x)=∫y : Base,∫s : ℝ,g (insert k y s) := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have p : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let q:=MeasurableEquiv.piFinSuccAbove (fun _ : Axis=>ℝ) k
  have h:=(measurePreserving_piFinSuccAbove (fun _ : Axis=>volume (α:=ℝ)) k).symm
  let f:=fun x : Axis→ℝ=>g (WithLp.toLp 2 x)
  have hf : Integrable f := (p.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg
  rw [show (∫ x,g x)=∫x,f x from p.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f]
  change (∫ x,f x ∂Measure.pi (fun _=>volume))=_
  rw [←h.integral_comp']
  have ht:Integrable (fun z : ℝ×Base=>f (q.symm z)) (volume.prod volume):=(h.integrable_comp_emb q.symm.measurableEmbedding).mpr hf
  exact integral_prod_symm _ ht

theorem slice_integrable (k : Axis) {g : V→ℝ} (hg : Integrable g) :
    ∀ᵐ y : Base,Integrable (fun s=>g (insert k y s)) := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have p : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let q:=MeasurableEquiv.piFinSuccAbove (fun _ : Axis=>ℝ) k
  have h:=(measurePreserving_piFinSuccAbove (fun _ : Axis=>volume (α:=ℝ)) k).symm
  let f:=fun x : Axis→ℝ=>g (WithLp.toLp 2 x)
  have hf : Integrable f := (p.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg
  have ht:Integrable (fun z : ℝ×Base=>f (q.symm z)) (volume.prod volume):=(h.integrable_comp_emb q.symm.measurableEmbedding).mpr hf
  exact ht.prod_left_ae

def pureD (u : V→ℝ) (k : Axis) (j : ℕ) := coordinateDerivative u (fun _ : Fin j=>k)

theorem pure_cont {u : V→ℝ} (hu : ContDiff ℝ ∞ u) (k : Axis) (j : ℕ) : Continuous (pureD u k j) := by
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ : Fin j=>unit 5 k)).continuous.comp
    (hu.continuous_iteratedFDeriv (mod_cast (le_top : (j:ℕ∞)≤⊤)))

theorem pure_deriv {u : V→ℝ} (hu : ContDiff ℝ ∞ u) (k : Axis) (j : ℕ) (y : Base) (s : ℝ) :
    HasDerivAt (fun t=>pureD u k j (insert k y t)) (pureD u k (j+1) (insert k y s)) s := by
  rw [show (fun t=>pureD u k j (insert k y t))=(fun t=>pureD u k j (insert k y 0+t • unit 5 k)) by funext t;rw [←insert_linear],insert_linear k y s]
  let F:=fun x : V=>iteratedFDeriv ℝ j u x (fun _=>unit 5 k)
  have diff : Differentiable ℝ F := fun x=>
    (hu.differentiable_iteratedFDeriv (m:=j) (mod_cast ENat.natCast_lt_top j) x).continuousMultilinear_apply_const _
  have dl : DifferentiableAt ℝ (fun t : ℝ=>F (insert k y 0+t • unit 5 k)) s :=
    diff.differentiableAt.comp s (by fun_prop)
  exact dl.hasDerivAt.congr_deriv ((hu.of_le (show ((j:WithTop ℕ∞)+1)≤∞ by exact_mod_cast (le_top : (j:ℕ∞)+1≤⊤))).contDiffAt.deriv_fderiv_add_smul)
end BoxSlice
end

section
namespace BoxSlice
open MeasureTheory Set Real Topology Filter BoxFaceMagnitude

theorem square_decay {f g : ℝ→ℝ} (d : ∀x,HasDerivAt f (g x) x) (cg : Continuous g)
    (hf : IntegrableOn (fun x=>f x^2) (Ioi 0)) (hg : IntegrableOn (fun x=>g x^2) (Ioi 0)) :
    Tendsto f atTop (𝓝 0) := by
  have cf:=continuous_iff_continuousAt.mpr (fun x=>(d x).continuousAt)
  have prod : IntegrableOn (fun x=>2*f x*g x) (Ioi 0) := by
    apply (hf.fun_add hg).mono'
    · exact (show Continuous (fun x=>2*f x*g x) by fun_prop).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_le];constructor <;> nlinarith [sq_nonneg (f x-g x),sq_nonneg (f x+g x)]
  have lim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (f:=fun x=>f x^2)
    (f':=fun x=>2*f x*g x) (fun x _=>(d x).pow 2 |>.congr_deriv (by simp)) prod hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using (continuous_sqrt.tendsto 0).comp lim

theorem half_lower {u v w z : ℝ→ℝ} (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (w x) x)
    (dw : ∀ x,HasDerivAt w (z x) x) (cz : Continuous z) (h0 : u 0=1) (h1 : v 0=0) (h2 : w 0=0)
    (iu : IntegrableOn (fun x=>u x^2) (Ioi 0)) (iv : IntegrableOn (fun x=>v x^2) (Ioi 0))
    (iw : IntegrableOn (fun x=>w x^2) (Ioi 0)) (iz : IntegrableOn (fun x=>z x^2) (Ioi 0)) :
    3≤∫ x in Ioi (0:ℝ),cost (u x) (v x) (w x) (z x) := by
  have cv:=continuous_iff_continuousAt.mpr (fun x=>(dv x).continuousAt)
  have cw:=continuous_iff_continuousAt.mpr (fun x=>(dw x).continuousAt)
  exact half_line_lower du dv dw cz h0 h1 h2 (square_decay du cv iu iv) (square_decay dv cw iv iw)
    (square_decay dw cz iw iz) (((iu.fun_add (iv.const_mul 3)).fun_add (iw.const_mul 3)).fun_add iz)

theorem zero_derivative_on_interval {a b c : ℝ} (lt : a<b) {f g : ℝ→ℝ} (cg : Continuous g)
    (der : ∀ x,HasDerivAt f (g x) x) (eq : ∀ x∈Icc a b,f x=c) : ∀ x∈Icc a b,g x=0 := by
  have on : Ioo a b ⊆ {x | g x=0} := by
    intro x hx
    have same : f =ᶠ[𝓝 x] fun _=>c := by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy;exact eq _ (Ioo_subset_Icc_self hy)
    exact (der x).unique ((hasDerivAt_const x c).congr_of_eventuallyEq same)
  have cl:=closure_minimal on (isClosed_eq cg continuous_const)
  rwa [closure_Ioo lt.ne] at cl

/-- The reparametrized exterior rays give three units of energy independently at either
face. The trace vanishing follows from constancy on the full interval. -/
theorem interval_rays {a b : ℝ} (lt : a<b) {u v w z : ℝ→ℝ}
    (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (w x) x) (dw : ∀ x,HasDerivAt w (z x) x)
    (cz : Continuous z) (eq : ∀x∈Icc a b,u x=1)
    (iu : Integrable (fun x=>u x^2)) (iv : Integrable (fun x=>v x^2))
    (iw : Integrable (fun x=>w x^2)) (iz : Integrable (fun x=>z x^2)) :
    3≤(∫ s in Ioi (0:ℝ),cost (u (b+s)) (v (b+s)) (w (b+s)) (z (b+s))) ∧
    3≤(∫ s in Ioi (0:ℝ),cost (u (a-s)) (v (a-s)) (w (a-s)) (z (a-s))) := by
  have cv:=continuous_iff_continuousAt.mpr (fun x=>(dv x).continuousAt)
  have cw:=continuous_iff_continuousAt.mpr (fun x=>(dw x).continuousAt)
  have ev:=zero_derivative_on_interval lt cv du eq
  have ew:=zero_derivative_on_interval lt cw dv ev
  have ma : a∈Icc a b := left_mem_Icc.mpr lt.le
  have mb : b∈Icc a b := right_mem_Icc.mpr lt.le
  constructor
  · have chain {f g : ℝ→ℝ} (d : ∀ x, HasDerivAt f (g x) x) (s : ℝ) :
        HasDerivAt (fun s=>f (b+s)) (g (b+s)) s := by
      simpa [Function.comp_def] using (d (b+s)).comp s ((hasDerivAt_const s b).add (hasDerivAt_id s))
    exact half_lower (chain du) (chain dv) (chain dw) (cz.comp (continuous_const.add continuous_id))
      (by simpa using eq b mb) (by simpa using ev b mb) (by simpa using ew b mb)
      (iu.comp_add_left b).integrableOn (iv.comp_add_left b).integrableOn (iw.comp_add_left b).integrableOn (iz.comp_add_left b).integrableOn
  · have chain {f g : ℝ→ℝ} (d : ∀ x, HasDerivAt f (g x) x) (s : ℝ) :
        HasDerivAt (fun s=>f (a-s)) (-g (a-s)) s := by
      simpa [Function.comp_def] using (d (a-s)).comp s ((hasDerivAt_const s a).sub (hasDerivAt_id s))
    have hn := half_lower (chain du) (fun s=>by simpa [Pi.neg_def] using (chain dv s).neg) (chain dw)
      (cz.comp (continuous_const.sub continuous_id)).neg (by simpa using eq a ma)
      (by simp [ev a ma]) (by simpa using ew a ma) (iu.comp_sub_left a).integrableOn
      (by simpa only [neg_sq] using (iv.comp_sub_left a).integrableOn)
      (iw.comp_sub_left a).integrableOn (by simpa only [neg_sq] using (iz.comp_sub_left a).integrableOn)
    simpa [cost] using hn
theorem interval_exterior {a b : ℝ} (lt : a<b) {u v w z : ℝ→ℝ}
    (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (w x) x) (dw : ∀ x,HasDerivAt w (z x) x)
    (cz : Continuous z) (eq : ∀x∈Icc a b,u x=1)
    (iu : Integrable (fun x=>u x^2)) (iv : Integrable (fun x=>v x^2))
    (iw : Integrable (fun x=>w x^2)) (iz : Integrable (fun x=>z x^2)) :
    6≤∫ x,if x∈Icc a b then 0 else cost (u x) (v x) (w x) (z x) := by
  let f:=fun s=>cost (u s) (v s) (w s) (z s)
  have fin : Integrable f := ((iu.fun_add (iv.const_mul 3)).fun_add (iw.const_mul 3)).fun_add iz
  have hi:=BoxTrial.glue_integral lt.le (fin.comp_sub_left a).integrableOn (fin.comp_add_left b).integrableOn (0:ℝ)
  have form : (fun x=>if x∈Icc a b then 0 else f x)=BoxTrial.glue a b (fun s=>f (a-s)) (fun s=>f (b+s)) 0 := by
    funext x;unfold BoxTrial.glue
    by_cases h : x<a
    · simp [h,not_le.mpr h]
    · by_cases g : b<x
      · simp [h,g,not_le.mpr g]
      · simp [h,g,le_of_not_gt h,le_of_not_gt g]
  change 6≤∫x,ite _ 0 (f x)
  rw [form,hi.2]
  obtain ⟨hr,hl⟩:=interval_rays lt du dv dw cz eq iu iv iw iz
  change 3≤∫x in Ioi 0,f (a-x) at hl
  change 3≤∫x in Ioi 0,f (b+x) at hr
  linarith
end BoxSlice
end

section
namespace BoxSlice
open scoped ContDiff
open MeasureTheory BoxFaceMagnitude BoxSobolev Set Finset
def baseSet (a b : Axis→ℝ) (k : Axis) : Set Base := Set.univ.pi (fun r=>Icc (a (k.succAbove r)) (b (k.succAbove r)))
def faceSlab (a b : Axis→ℝ) (k : Axis) : Set V := {x|x k∉Icc (a k) (b k) ∧ ∀j,j≠k→x j∈Icc (a j) (b j)}
def lineCost (u : V→ℝ) (k : Axis) (x : V) := cost (pureD u k 0 x) (pureD u k 1 x) (pureD u k 2 x) (pureD u k 3 x)
def area (a b : Axis→ℝ) (k : Axis) := ∏ r : Fin 4,(b (k.succAbove r)-a (k.succAbove r))
def volumeTerm (a b : Axis→ℝ) := ∏ k,(b k-a k)
theorem base_volume {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) (k : Axis) : volume.real (baseSet a b k)=area a b k := by
  unfold baseSet area Measure.real
  rw [volume_pi_pi]
  simp [ENNReal.toReal_prod,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (hab _))]

theorem slab_measurable (a b : Axis→ℝ) (k : Axis) : MeasurableSet (faceSlab a b k) := by
  unfold faceSlab
  simp only [Set.setOf_and,Set.setOf_forall]
  exact ((measurableSet_Icc.preimage (PiLp.continuous_apply _ _ k).measurable).compl).inter
    (MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _ : j≠k=>measurableSet_Icc.preimage (PiLp.continuous_apply _ _ j).measurable)))

theorem base_measurable (a b : Axis→ℝ) (k : Axis) : MeasurableSet (baseSet a b k) := MeasurableSet.univ_pi (fun _=>measurableSet_Icc)

theorem insert_in_box {a b : Axis→ℝ} {k : Axis} {y : Base} {s : ℝ} :
    insert k y s∈box a b ↔ s∈Icc (a k) (b k) ∧ y∈baseSet a b k := by
  simp [box,Fin.forall_iff_succAbove k,insert,baseSet,Pi.le_def,forall_and];tauto

theorem insert_in_slab {a b : Axis→ℝ} {k : Axis} {y : Base} {s : ℝ} :
    insert k y s∈faceSlab a b k ↔ s∉Icc (a k) (b k) ∧ y∈baseSet a b k := by
  simp [faceSlab,Fin.forall_iff_succAbove k,insert,baseSet,Fin.succAbove_ne,Pi.le_def,forall_and]

theorem lineCost_integrable {u : V→ℝ} (k : Axis)
    (h : ∀ j≤3,Integrable (fun x=>pureD u k j x^2)) : Integrable (lineCost u k) :=
  (((h 0 (by decide)).fun_add ((h 1 (by decide)).const_mul 3)).fun_add ((h 2 (by decide)).const_mul 3)).fun_add (h 3 (by decide))

theorem face_lower {a b : Axis→ℝ} (hab : ∀ k,a k<b k) {u : V→ℝ} (smooth : ContDiff ℝ ∞ u)
    (eq : ∀x∈box a b,u x=1) (k : Axis) (h : ∀ j≤3,Integrable (fun x=>pureD u k j x^2)) :
    6*area a b k ≤∫x,(faceSlab a b k).indicator (lineCost u k) x := by
  let base:=baseSet a b k
  let sl:=faceSlab a b k
  let val:=sl.indicator (lineCost u k)
  have hi : Integrable val := (lineCost_integrable k h).indicator (slab_measurable a b k)
  have areaEq : (∫y : Base,base.indicator (fun _=>(6:ℝ)) y)=6*area a b k := by
    rw [integral_indicator (base_measurable a b k),setIntegral_const,base_volume (fun j=>(hab j).le)]
    simp [smul_eq_mul,mul_comm]
  rw [←areaEq,plane_integral k hi]
  have hv:=hi
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have mp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let q:=MeasurableEquiv.piFinSuccAbove (fun _ : Axis=>ℝ) k
  have mp2:=(measurePreserving_piFinSuccAbove (fun _ : Axis=>volume (α:=ℝ)) k).symm
  have ih:Integrable (val ∘ fun x : Axis→ℝ=>WithLp.toLp 2 x) := (mp.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hi
  have ih2 : Integrable (fun p : ℝ×Base=>val (insert k p.2 p.1)) (volume.prod volume) := (mp2.integrable_comp_emb q.symm.measurableEmbedding).mpr ih
  have bfin : volume base ≠ ⊤ := by
    change volume (Set.univ.pi _)≠⊤
    rw [volume_pi_pi];exact ENNReal.prod_ne_top (fun _ _=>measure_Icc_lt_top.ne)
  apply integral_mono_ae ((integrableOn_const bfin).integrable_indicator (base_measurable a b k)) ih2.integral_prod_right
  filter_upwards [slice_integrable k (h 0 (by decide)),slice_integrable k (h 1 (by decide)),
    slice_integrable k (h 2 (by decide)),slice_integrable k (h 3 (by decide))] with y i0 i1 i2 i3
  by_cases hy : y∈base
  · rw [indicator_of_mem hy]
    have z : ∀s∈Icc (a k) (b k),pureD u k 0 (insert k y s)=1 := by
      intro s hs;simpa [pureD,coordinateDerivative] using eq _ (insert_in_box.mpr ⟨hs,hy⟩)
    have bound:=interval_exterior (hab k) (pure_deriv smooth k 0 y) (pure_deriv smooth k 1 y) (pure_deriv smooth k 2 y)
      ((pure_cont smooth k 3).comp (by rw [show (insert k y)=(fun t=>insert k y 0+t • unit 5 k) by funext t;exact insert_linear k y t];fun_prop)) z i0 i1 i2 i3
    change y∈baseSet a b k at hy
    convert bound using 2
    funext s
    by_cases ins : s∈Icc (a k) (b k) <;> simp [val,sl,Set.indicator,insert_in_slab,hy,ins,lineCost]
  · rw [indicator_of_notMem hy]
    apply integral_nonneg;intro s
    by_cases hh : insert k y s∈sl
    · exact False.elim (hy (insert_in_slab.mp hh).2)
    · simp [val,hh]
end BoxSlice
end

section
namespace BoxSlice
open MeasureTheory Real Set Finset BoxSobolev BoxFaceMagnitude
open scoped ContDiff

def pointEnergy (u : V→ℝ) (x : V) :=
  ∑j∈range 4,((3:ℕ).choose j:ℝ)*∑w : Fin j→Axis,coordinateDerivative u w x^2

def squareFinite (u : V→ℝ) := ∀ j≤3,∀ w : Fin j→Axis,Integrable (fun x=>coordinateDerivative u w x^2)

theorem lineCost_le (u : V→ℝ) (k : Axis) (x : V) : lineCost u k x ≤ pointEnergy u x := by
  have each (j : ℕ) : pureD u k j x^2 ≤ ∑w : Fin j→Axis,coordinateDerivative u w x^2 :=
    single_le_sum (f:=fun w : Fin j→Axis=>coordinateDerivative u w x^2) (fun _ _=>sq_nonneg _) (mem_univ (fun _=>k))
  have h:=(sum_le_sum (s:=range 4) (fun j _=>mul_le_mul_of_nonneg_left (each j) (by positivity : 0≤((3:ℕ).choose j:ℝ))))
  exact le_trans (le_of_eq (by simp [lineCost,cost,sum_range_succ,Nat.choose])) h

theorem box_measurable (a b : Axis→ℝ) : MeasurableSet (box a b) := by
  change MeasurableSet {x : V|∀k,x k∈Icc (a k) (b k)}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun k=>measurableSet_Icc.preimage (PiLp.continuous_apply _ _ k).measurable)

theorem box_volume {a b : Axis→ℝ} (h : ∀k,a k≤b k) : volume.real (box a b)=volumeTerm a b := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have p : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let bset:=Set.univ.pi (fun k=>Icc (a k) (b k))
  have eq : box a b=e⁻¹' bset := by ext x;simp [box,bset,e,Pi.le_def,forall_and]
  rw [eq,Measure.real,p.measure_preimage (MeasurableSet.univ_pi (fun _=>measurableSet_Icc)).nullMeasurableSet]
  rw [volume_pi_pi]
  simp [volumeTerm,ENNReal.toReal_prod,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (h _))]

theorem slab_energy_le {a b : Axis→ℝ} {u : V→ℝ} (eq : ∀x∈box a b,u x=1) (x : V) :
    ((box a b).indicator (fun _=>(1:ℝ)) x)+∑k,(faceSlab a b k).indicator (lineCost u k) x ≤ pointEnergy u x := by
  by_cases inbox : x∈box a b
  · have outside (k : Axis) : x∉faceSlab a b k := fun z=>z.1 (inbox k)
    simp [inbox,outside]
    have h:=lineCost_le u 0 x
    apply le_trans _ h
    have z : pureD u 0 0 x=1 := by simpa [pureD,coordinateDerivative] using eq x inbox
    unfold lineCost cost;rw [z]
    nlinarith [sq_nonneg (pureD u 0 1 x),sq_nonneg (pureD u 0 2 x),sq_nonneg (pureD u 0 3 x)]
  · rw [indicator_of_notMem inbox,zero_add]
    by_cases one : ∃k,x∈faceSlab a b k
    · obtain ⟨k,hk⟩:=one
      rw [sum_eq_single k,indicator_of_mem hk]
      · exact lineCost_le u k x
      · intro j _ ne;apply indicator_of_notMem;intro h
        exact h.1 (hk.2 j ne)
      · simp
    · have none:=not_exists.mp one
      simp [none,pointEnergy]
      positivity

theorem energy_integral {u : V→ℝ} (h : squareFinite u) :
    Integrable (pointEnergy u) ∧ (∫ x,pointEnergy u x)=physicalEnergy u := by
  have hi (j : ℕ) (hj : j∈range 4) : Integrable (fun x=>∑w : Fin j→Axis,coordinateDerivative u w x^2) :=
    integrable_finsetSum _ (fun w _=>h j (by have :=mem_range.mp hj;omega) w)
  have outer (j : ℕ) (hj : j∈range 4) := (hi j hj).const_mul (((3:ℕ).choose j:ℝ))
  refine ⟨integrable_finsetSum _ outer,?_⟩
  unfold pointEnergy physicalEnergy
  rw [integral_finsetSum _ outer]
  apply sum_congr rfl;intro j hj
  rw [integral_const_mul,integral_finsetSum _ (fun w _=>h j (by have :=mem_range.mp hj;omega) w)]
  simp [Real.norm_eq_abs]

theorem physical_lower {a b : Axis→ℝ} (hab : ∀ k,a k<b k) {u : V→ℝ} (smooth : ContDiff ℝ ∞ u)
    (eq : ∀x∈box a b,u x=1) (h : squareFinite u) :
    volumeTerm a b+6*(∑k,area a b k)≤physicalEnergy u := by
  have bxne : volume (box a b)≠⊤ := by
    have pos : 0<volume.real (box a b) := by rw [box_volume (fun k=>(hab k).le)];exact prod_pos (fun k _=>sub_pos.mpr (hab k))
    intro he
    simp [Measure.real,he] at pos
  let bterm:=(box a b).indicator (fun _=>(1:ℝ))
  let slab :=fun k=>(faceSlab a b k).indicator (lineCost u k)
  have bi : Integrable bterm := (integrableOn_const bxne).integrable_indicator (box_measurable a b)
  have si (k : Axis) : Integrable (slab k) := (lineCost_integrable k (fun j hj=>h j hj _)).indicator (slab_measurable a b k)
  have sumI : Integrable (fun x=>∑k,slab k x) := integrable_finsetSum _ (fun k _=>si k)
  have bound:=integral_mono (bi.fun_add sumI) (energy_integral h).1 (slab_energy_le eq)
  have beq : (∫x,bterm x)=volumeTerm a b := by
    rw [integral_indicator (box_measurable a b),setIntegral_const,box_volume (fun k=>(hab k).le)];simp
  rw [integral_add bi sumI,beq,integral_finsetSum _ (fun k _=>si k),(energy_integral h).2] at bound
  rw [mul_sum]
  exact (add_le_add (le_refl (volumeTerm a b)) (sum_le_sum (fun k _=>face_lower hab smooth eq k (fun j hj=>h j hj _)))).trans bound

end BoxSlice
end

section
namespace CubeMagnitude
open MeasureTheory Set
open scoped ENNReal
abbrev V := EuclideanSpace ℝ (Fin 4)
def cube (a b : ℝ) : Set V := {z | ∀ i, a≤z i ∧ z i≤b}
def unitCube := cube 0 1
theorem cube_preimage (a b : ℝ) : cube a b=(WithLp.ofLp : V→(Fin 4→ℝ)) ⁻¹' Icc (fun _ => a) (fun _ => b) := by
  ext z;exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
theorem cube_closed (a b : ℝ) : IsClosed (cube a b) := by rw [cube_preimage];exact isClosed_Icc.preimage (PiLp.continuous_ofLp ..)
theorem cube_volume (a b : ℝ) : volume (cube a b)=ENNReal.ofReal (b-a)^4 := by
  rw [cube_preimage,PiLp.volume_preserving_ofLp (Fin 4) |>.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi];simp
theorem cube_unit_mass : volume unitCube=1 := by simp [unitCube,cube_volume]
end CubeMagnitude
end

section
namespace CubeMagnitude
open Set FirstMagnitude
theorem ratios_isometric_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X→Y} (hf : Isometry f) (S : Set X) (t : ℝ) : ratios (f '' S) t=ratios S t := by
  classical
  ext r
  constructor
  · rintro (h|⟨n,q,a,hq,mass,pos,hr⟩)
    · exact Or.inl h
    choose p hp he using hq
    have e : energy (fun i j => Real.exp (-(t*dist (q i) (q j)))) a=
        energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
      simp only [←he,hf.dist_eq]
    exact Or.inr ⟨n,p,a,hp,mass,e ▸ pos,e ▸ hr⟩
  · rintro (h|⟨n,p,a,hp,mass,pos,hr⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i => f (p i),a,fun i => ⟨p i,hp i,rfl⟩,mass,
      by simpa only [hf.dist_eq] using pos,by simpa only [hf.dist_eq] using hr⟩

abbrev V5 := EuclideanSpace ℝ (Fin 5)
def prepend (a : ℝ) (z : V) : V5 := WithLp.toLp 2 (Fin.cons a z.ofLp)

theorem prepend_isometry (a : ℝ) : Isometry (prepend a) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succ]
  simp [prepend]

/-- The interval in the first coordinate and the unit interval in the four other coordinates. -/
def prism (a b : ℝ) : Set V5 :=
  {z | a≤z 0 ∧ z 0≤b ∧ ∀ i : Fin 4, 0≤z i.succ ∧ z i.succ≤1}

theorem common_face : prism (-1) 0 ∩ prism 0 1 = prepend 0 '' unitCube := by
  ext z
  constructor
  · rintro ⟨l,r⟩
    let p : V := WithLp.toLp 2 (fun i : Fin 4 => z i.succ)
    refine ⟨p,r.2.2,?_⟩
    apply WithLp.ofLp_injective;funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact le_antisymm r.1 l.2.1
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨by norm_num [prepend],by norm_num [prepend],hp⟩,⟨by norm_num [prepend],by norm_num [prepend],hp⟩⟩

theorem common_face_magnitude (t : ℝ) :
    magnitude (prism (-1) 0 ∩ prism 0 1) t=magnitude unitCube t := by
  simp only [common_face,magnitude,ratios_isometric_image (prepend_isometry 0)]

theorem prism_preimage (a b : ℝ) : prism a b=(WithLp.ofLp : V5→(Fin 5→ℝ)) ⁻¹'
    Icc (Fin.cons a (fun _ : Fin 4 => 0)) (Fin.cons b (fun _ : Fin 4 => 1)) := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => Fin.cases h.1 (fun j => (h.2.2 j).1) i,
      fun i => Fin.cases h.2.1 (fun j => (h.2.2 j).2) i⟩
  · intro h
    exact ⟨h.1 0,h.2 0,fun j => ⟨h.1 j.succ,h.2 j.succ⟩⟩

theorem prism_compact (a b : ℝ) : IsCompact (prism a b) := by
  rw [prism_preimage]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 5 => ℝ)).isCompact_preimage).2 isCompact_Icc

theorem prism_convex (a b : ℝ) : Convex ℝ (prism a b) := by
  rw [prism_preimage]
  exact (convex_Icc _ _).linear_preimage ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).toLinearEquiv.toLinearMap)

theorem prism_union : prism (-1) 0 ∪ prism 0 1 = prism (-1) 1 := by
  ext z
  constructor
  · rintro (l|r)
    · exact ⟨l.1,by linarith [l.2.1],l.2.2⟩
    · exact ⟨by linarith [r.1],r.2.1,r.2.2⟩
  · intro h
    by_cases hz : z 0≤0
    · exact Or.inl ⟨h.1,hz,h.2.2⟩
    · exact Or.inr ⟨le_of_not_ge hz,h.2.1,h.2.2⟩

theorem translate_prism (a b c : ℝ) : (fun z : V5 => z+prepend c 0) '' prism a b =
    prism (a+c) (b+c) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,?_,?_⟩
    · change a+c≤x 0+c;linarith [hx.1]
    · change x 0+c≤b+c;linarith [hx.2.1]
    · intro i;simpa [prepend] using hx.2.2 i
  · intro hz
    refine ⟨z-prepend c 0,?_,sub_add_cancel ..⟩
    refine ⟨?_,?_,?_⟩
    · change a≤z 0-c;linarith [hz.1]
    · change z 0-c≤b;linarith [hz.2.1]
    · intro i;simpa [prepend] using hz.2.2 i

theorem translated_magnitude (a b c t : ℝ) :
    magnitude (prism (a+c) (b+c)) t=magnitude (prism a b) t := by
  rw [←translate_prism,magnitude,ratios_isometric_image (isometry_add_right _)]
  rfl
end CubeMagnitude
end

section
namespace BoxSlice
open MeasureTheory BoxSobolev FirstMagnitude CubeMagnitude Set Real Finset Filter Topology
open scoped ContDiff

theorem magn_scaled {t : ℝ} (ht : 0<t) (S : Set V) :
    magnitude ((fun x : V=>t • x) '' S) 1=magnitude S t := by
  unfold magnitude
  congr 1
  ext r
  have d (x y : V) : dist (t • x) (t • y)=t*dist x y := by
    rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ht.le]
  constructor
  · rintro (h|⟨n,q,w,hq,mass,pos,hr⟩)
    · exact Or.inl h
    choose p hp he using hq
    have e : energy (fun i j=>exp (-(1*dist (q i) (q j)))) w=energy (fun i j=>exp (-(t*dist (p i) (p j)))) w := by simp only [←he,d,one_mul]
    exact Or.inr ⟨n,p,w,hp,mass,e ▸ pos,e ▸ hr⟩
  · rintro (h|⟨n,p,w,hp,mass,pos,hr⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i=>t • p i,w,fun i=>⟨p i,hp i,rfl⟩,mass,by simpa only [d,one_mul] using pos,by simpa only [d,one_mul] using hr⟩

theorem image_box (a b : Axis→ℝ) {t : ℝ} (ht : 0<t) :
    (fun x : V=>t • x) '' box a b=box (fun k=>t*a k) (fun k=>t*b k) := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩ k;exact ⟨mul_le_mul_of_nonneg_left (hy k).1 ht.le,mul_le_mul_of_nonneg_left (hy k).2 ht.le⟩
  · intro h
    refine ⟨t⁻¹ • x,fun k=>?_,by simp [smul_smul,ht.ne']⟩
    change a k≤t⁻¹*x k ∧ t⁻¹*x k≤b k
    rw [←div_eq_inv_mul]
    exact ⟨(le_div_iff₀ ht).mpr (by simpa [mul_comm] using (h k).1),(div_le_iff₀ ht).mpr (by simpa [mul_comm] using (h k).2)⟩

theorem volume_scale (a b : Axis→ℝ) (t : ℝ) :
    volumeTerm (fun k=>t*a k) (fun k=>t*b k)= t^5*volumeTerm a b := by
  simp [volumeTerm,←mul_sub,prod_mul_distrib]

theorem area_scale (a b : Axis→ℝ) (t : ℝ) (k : Axis) :
    area (fun r=>t*a r) (fun r=>t*b r) k= t^4*area a b k := by
  simp [area,←mul_sub,prod_mul_distrib]

theorem area_complement (a b : Axis→ℝ) (k : Axis) :
    (∏ m∈({k}:Finset Axis)ᶜ,(b m-a m))=area a b k := by
  classical
  let l:=fun j=>b j-a j
  have eq : ({k}:Finset Axis)ᶜ=Finset.univ.image k.succAbove := by
    ext i;simp [Fin.exists_succAbove_eq_iff]
  rw [eq,prod_image (fun _ _ _ _ e=>k.succAbove_right_injective e)]
  rfl

theorem recover_faces {a b : Axis→ℝ} (hab : ∀k,a k<b k) {M : ℝ}
    (h : ∀ δ>0,∃ u : V→ℝ, ContDiff ℝ ∞ u ∧ squareFinite u ∧
      (∀ x∈box (erodeLow a δ) (erodeHigh b δ),u x=1) ∧ physicalEnergy u≤M) :
    volumeTerm a b+6*(∑ k,area a b k)≤M := by
  let val (δ : ℝ):= volumeTerm (erodeLow a δ) (erodeHigh b δ)+6*∑ k,area (erodeLow a δ) (erodeHigh b δ) k
  have cont : Continuous val := by unfold val volumeTerm area erodeLow erodeHigh;fun_prop
  have lim : Tendsto val (𝓝[>] 0) (𝓝 (val 0)):=cont.continuousAt.continuousWithinAt
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0,∀k,erodeLow a δ k<erodeHigh b δ k := by
    apply eventually_all.mpr;intro k
    have h0: a k+0<b k-0 := by simpa using hab k
    exact ((continuous_const.add continuous_id).continuousAt.eventually_lt (continuous_const.sub continuous_id).continuousAt h0).filter_mono nhdsWithin_le_nhds
  have hb:val 0≤M := le_of_tendsto lim (by
    filter_upwards [pos,self_mem_nhdsWithin] with δ hwidth hd
    obtain ⟨u,sm,fin,eq,ub⟩:=h δ hd
    exact (physical_lower hwidth sm eq fin).trans ub)
  simpa [val,volumeTerm,area,erodeLow,erodeHigh] using hb

end BoxSlice
end

section
namespace BoxSlice
open MeasureTheory FirstMagnitude Real Finset Set

theorem magnitude_le_trial {a b : Axis→ℝ} (hab : ∀k,a k≤b k) :
    64*π^2*magnitude (box a b) 1≤BoxTrial.trialEnergy a b := by
  have ui : Integrable (BoxTrial.trial a b) := BoxTrial.integrable_tensor (fun k=>BoxTrial.plateau_integrable (hab k) 0)
  have h:=BoxFourier.physical_upper (S:=box a b) (BoxTrial.trial a b) (fun _ w=>BoxTrial.field a b w)
    (BoxTrial.trial_continuous hab) ui (fun _ hx=>BoxTrial.trial_one hx)
    (fun _ _ w=>BoxTrial.field_integrable hab w) (fun _ _ w=>(BoxTrial.field_square hab w).1)
    (fun _ hj w ξ=>by
      have h := BoxTrial.field_fourier hab hj w ξ
      norm_num [BoxTrial.multiplier,BoxFourier.multiplier] at h ⊢
      exact h)
  simpa [BoxFourier.fieldEnergy,BoxTrial.trialEnergy,Real.norm_eq_abs] using h

theorem magnitude_upper_faces {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) :
    ∃ C : ℝ,∀ t : ℝ,1≤t→64*π^2*magnitude (box a b) t - t^5*volumeTerm a b -
      6*t^4*(∑k,area a b k)≤C*t^3 := by
  obtain ⟨C,ub⟩:=BoxTrial.trial_face_estimate hab
  refine ⟨C,fun t ht=>?_⟩
  have hp:=zero_lt_one.trans_le ht
  have upper:=magnitude_le_trial (fun k=>mul_le_mul_of_nonneg_left (hab k) hp.le)
  rw [←image_box a b hp,magn_scaled hp] at upper
  have trialBound:=(abs_le.mp (ub t ht)).2
  simp_rw [area_complement] at trialBound
  change _-t^5*volumeTerm a b-6*t^4*(∑ k,area a b k)≤_ at trialBound
  linarith only [upper,trialBound]
end BoxSlice
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Finset
open scoped SchwartzMap ContDiff
theorem cube_compact (a b : ℝ) : IsCompact (cube a b) := by
  rw [cube_preimage]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).isCompact_preimage).2 isCompact_Icc

/-- Smooth tests equal to one on the unit cube and supported in its coordinatewise enlargement. -/
theorem cutoff {δ : ℝ} (hδ : 0<δ) : ∃ f : SchwartzMap V ℂ,
    (∀ x∈unitCube,f x=1) ∧ (∫ x,‖f x‖^2)≤(1+2*δ)^4 := by
  classical
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/2,1/2+δ,by norm_num,by linarith⟩
  let p (x : V) : ℝ := ∏ i : Fin 4,b (x i)
  let f (x : V) : ℂ := p x
  let A := cube (-δ) (1+δ)
  have sup : Function.support f⊆A := by
    intro x hx i
    have h : b (x i) ≠ 0 := by
      intro hz
      have zero : p x=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      exact hx (by simp [f,zero])
    have hi := lt_of_not_ge (mt (fun q => b.zero_of_le_dist q) h)
    change dist (x i) (1/2:ℝ)<1/2+δ at hi
    rw [Real.dist_eq,abs_lt] at hi
    constructor <;> linarith [hi.1,hi.2]
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact (cube_compact _ _) sup
  have smooth : ContDiff ℝ ∞ f := by
    apply Complex.ofRealCLM.contDiff.comp
    exact contDiff_prod (t := Finset.univ) (f := fun (i : Fin 4) (x : V) => b (x i))
      (fun i _ => b.contDiff.comp (contDiff_piLp_apply 2 (i := i)))
  refine ⟨hc.toSchwartzMap smooth,?_,?_⟩
  · intro x hx
    change ((p x : ℝ):ℂ)=1
    have one (i : Fin 4) : b (x i)=1 := by
      apply b.one_of_mem_closedBall
      change dist (x i) (1/2:ℝ)≤1/2
      rw [Real.dist_eq,abs_le];exact ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
    simp [p,one]
  · change (∫ x,‖f x‖^2)≤_
    have ha : MeasurableSet A := (cube_closed _ _).measurableSet
    have ma : volume A≠⊤ := (cube_compact _ _).measure_ne_top
    have q := integral_mono_of_nonneg (μ := (volume : Measure V)) (f := fun x => ‖f x‖^2)
      (g := A.indicator (fun _ => (1:ℝ))) (ae_of_all _ (fun _ => sq_nonneg _))
      (integrable_indicator_iff ha |>.mpr (integrableOn_const ma))
      (ae_of_all _ (fun x => by
        by_cases h : x∈A
        · rw [Set.indicator_of_mem h]
          have non : 0≤p x := Finset.prod_nonneg (fun _ _ => b.nonneg)
          have le1 : p x≤1 := Finset.prod_le_one₀ (fun _ _ => b.nonneg) (fun _ _ => b.le_one)
          simpa [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non] using
            (show (p x)^2≤1 by nlinarith [mul_nonneg non (sub_nonneg.mpr le1)])
        · have zero : f x=0 := Function.notMem_support.mp (fun h' => h (sup h'))
          simp [Set.indicator_of_notMem h,zero]))
    rw [integral_indicator_const (1:ℝ) ha,smul_eq_mul,mul_one,measureReal_def,cube_volume] at q
    simpa [ENNReal.toReal_pow,ENNReal.toReal_ofReal (show 0≤1+2*δ by linarith),
      show 1+δ-(-δ)=1+2*δ by ring] using q
end CubeMagnitude
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped SchwartzMap FourierTransform RealInnerProductSpace Topology
def stretch (f : SchwartzMap V ℂ) {t : ℝ} (ht : t≠0) : SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ V t⁻¹ (inv_ne_zero ht)).toContinuousLinearEquiv) f

theorem stretch_apply (f : SchwartzMap V ℂ) {t : ℝ} (ht : t≠0) (x : V) :
    stretch f ht x=f (t⁻¹ • x) := rfl

theorem ratios_stretch {S : Set V} {t : ℝ} (ht : 0<t) :
    ratios S t ⊆ ratios ((t • ·) '' S) 1 := by
  rintro r (hr|⟨n,p,a,hS,ha,hp,hr⟩)
  · exact Or.inl hr
  have ev : energy (fun i j => exp (-(1*dist (t • p i) (t • p j)))) a =
      energy (fun i j => exp (-(t*dist (p i) (p j)))) a := by
    simp [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
  exact Or.inr ⟨n,fun i => t • p i,a,fun i => ⟨p i,hS i,rfl⟩,ha,ev ▸ hp,ev ▸ hr⟩

theorem fourier_stretch (f : SchwartzMap V ℂ) {t : ℝ} (ht : 0<t) (ξ : V) :
    𝓕 (stretch f ht.ne') ξ=t^4 • 𝓕 f (t • ξ) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
  let F (v : V) := 𝐞 (-⟪v,t • ξ⟫) • f v
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) F ht.le
  convert h using 1
  · apply integral_congr_ae;apply ae_of_all;intro x
    simp [F,stretch_apply,real_inner_smul_left,real_inner_smul_right,ht.ne']
  · simp [F,V]

def weight (x : V) : ℝ := (1+4*π^2*‖x‖^2)^((5:ℝ)/2)
def spectral (f : SchwartzMap V ℂ) : ℝ := ∫ ξ,weight ξ*‖𝓕 f ξ‖^2
def scaledSpectral (f : SchwartzMap V ℂ) (t : ℝ) : ℝ :=
  ∫ ξ,weight (t⁻¹ • ξ)*‖𝓕 f ξ‖^2

theorem stretch_spectral (f : SchwartzMap V ℂ) {t : ℝ} (ht : 0<t) :
    spectral (stretch f ht.ne') = t^4 * scaledSpectral f t := by
  let F (z : V) := weight (t⁻¹ • z)*‖𝓕 f z‖^2
  have sub := Measure.integral_comp_smul_of_nonneg (volume : Measure V) F t (hR := ht.le)
  calc
    spectral (stretch f ht.ne') = ∫ ξ,(t^4)^2*F (t • ξ) := by
      unfold spectral;apply integral_congr_ae;apply ae_of_all;intro x
      simp [fourier_stretch f ht,F,smul_smul,ht.ne',Real.norm_eq_abs,abs_of_nonneg ht.le]
      ring
    _ = t^4 * scaledSpectral f t := by
      rw [integral_const_mul,sub]
      simp [V,scaledSpectral,F,smul_eq_mul]
      field_simp

theorem weighted_norm_integrable (f : SchwartzMap V ℂ) :
    Integrable (fun ξ => (1+4*π^2*‖ξ‖^2)^3*‖f ξ‖^2) := by
  let a : ℝ := 4*π^2
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have h := (f.integrable_pow_mul volume 0).add
    (((f.integrable_pow_mul volume 2).const_mul (3*a)).add
      (((f.integrable_pow_mul volume 4).const_mul (3*a^2)).add
        ((f.integrable_pow_mul volume 6).const_mul (a^3))))
  apply (h.const_mul C).mono' (by fun_prop)
  apply ae_of_all;intro ξ
  change |(1+a*‖ξ‖^2)^3*‖f ξ‖^2| ≤ _
  rw [abs_of_nonneg (by dsimp [a];positivity)]
  have B := SchwartzMap.norm_le_seminorm ℝ f ξ
  have N : 0≤1+a*‖ξ‖^2 := by dsimp [a];positivity
  change _ ≤ C*(‖ξ‖^0*‖f ξ‖+(3*a*(‖ξ‖^2*‖f ξ‖)+(3*a^2*(‖ξ‖^4*‖f ξ‖)+a^3*(‖ξ‖^6*‖f ξ‖))))
  calc
    _ ≤ (1+a*‖ξ‖^2)^3*(C*‖f ξ‖) := by
      rw [sq (‖f ξ‖)];gcongr
    _ = _ := by ring

theorem scaledSpectral_limit (f : SchwartzMap V ℂ) :
    Tendsto (scaledSpectral f) atTop (𝓝 (∫ x,‖f x‖^2)) := by
  rw [←SchwartzMap.integral_norm_sq_fourier f]
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ : V => (1+4*π^2*‖ξ‖^2)^3*‖𝓕 f ξ‖^2)
  · apply Eventually.of_forall;intro t;unfold weight;fun_prop
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    apply ae_of_all;intro ξ
    have non : 0≤1+4*π^2*‖t⁻¹ • ξ‖^2 := by positivity
    change |(1+4*π^2*‖t⁻¹ • ξ‖^2)^((5:ℝ)/2)*‖𝓕 f ξ‖^2|≤_
    rw [abs_of_nonneg (mul_nonneg (rpow_nonneg non _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have tpos : 0<t := by linarith
    have small : ‖t⁻¹ • ξ‖≤‖ξ‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tpos)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)
    calc
      _ ≤ (1+4*π^2*‖ξ‖^2)^((5:ℝ)/2) := by gcongr
      _ ≤ (1+4*π^2*‖ξ‖^2)^(3:ℝ) := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by norm_num)
      _ = _ := by norm_num
  · exact weighted_norm_integrable (𝓕 f)
  · apply ae_of_all;intro ξ
    have lim : Tendsto (fun t : ℝ => t⁻¹ • ξ) atTop (𝓝 (0:V)) := by
      simpa only [zero_smul] using ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).smul_const ξ)
    have W : Continuous weight := by unfold weight;fun_prop
    simpa [weight] using (W.continuousAt.tendsto.comp lim).mul_const (‖𝓕 f ξ‖^2)
end CubeMagnitude
end

section
namespace CubeMagnitude
open FirstMagnitude MeasureTheory Set Finset Real Filter
open scoped Topology ENNReal
def uniform : Measure V := volume.restrict unitCube
instance : IsProbabilityMeasure uniform := by constructor;simpa [uniform] using cube_unit_mass
theorem uniform_mem : ∀ᵐ z ∂uniform,z∈unitCube := ae_restrict_mem (cube_closed _ _).measurableSet
theorem cube_zero : (0:V)∈unitCube := by intro i;norm_num
def K (t : ℝ) (u v : V) := exp (-(t*dist u v))
def totalEnergy (t : ℝ) := ∫ p : V × V,K t p.1 p.2 ∂uniform.prod uniform
theorem testEnergy (s : SimpleFunc V V) {t : ℝ} (ht : 0<t) :
    (∫ p : V × V,K t (s p.1) (s p.2) ∂uniform.prod uniform) =
      ∑ u∈s.range,∑ v∈s.range, uniform.real (s ⁻¹' {u})*uniform.real (s ⁻¹' {v})*K t u v := by
  classical
  have sample (f : V→ℝ) : (∫ p,f (s p) ∂uniform)=∑ v∈s.range,uniform.real (s ⁻¹' {v})*f v := by
    have pt (p : V) : f (s p)=∑ v∈s.range,(s ⁻¹' {v}).indicator (fun _ => f v) p := by
      rw [sum_eq_single (s p)]
      · simp
      · exact fun v _ ne => Set.indicator_of_notMem (show p∉s ⁻¹' {v} from Ne.symm ne) _
      · exact fun h => False.elim (h (s.mem_range_self p))
    simp_rw [pt]
    rw [integral_finsetSum _ (fun v _ => (integrable_const _).indicator (s.measurableSet_fiber v))]
    simp only [integral_indicator_const _ (s.measurableSet_fiber _),smul_eq_mul]
  have F : Integrable (fun p : V × V => K t (s p.1) (s p.2)) (uniform.prod uniform) :=
    (integrable_const (1:ℝ)).mono' (by unfold K;fun_prop (disch := exact s.measurable)) (ae_of_all _ (fun p => by
      change |exp _|≤1
      rw [abs_of_pos (exp_pos _),←exp_zero]
      exact exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht.le dist_nonneg))))
  rw [integral_prod _ F,sample (fun p => ∫ v,K t p (s v) ∂uniform)]
  apply sum_congr rfl;intro u _
  rw [sample,Finset.mul_sum];apply sum_congr rfl;intro v _;ring

theorem test_ratio {S : Set V} (s : SimpleFunc V V) (hS : ∀ z,s z∈S) {t : ℝ} (ht : 0<t) :
    0 < (∫ p : V × V,K t (s p.1) (s p.2) ∂uniform.prod uniform) ∧
    (∫ p : V × V,K t (s p.1) (s p.2) ∂uniform.prod uniform)⁻¹∈ratios S t := by
  classical
  let e := (Fintype.equivFin s.range).symm
  let p (i : Fin (Fintype.card s.range)) : V := (e i).1
  let a (i : Fin (Fintype.card s.range)) : ℝ := uniform.real (s ⁻¹' {p i})
  have total (f : V→ℝ) : (∑ i,f (p i))=∑ q∈s.range,f q := (e.sum_comp (fun j => f j.1)).trans (s.range.sum_attach f)
  have w (q : V) : 0≤uniform.real (s ⁻¹' {q}) := measureReal_nonneg
  have mass : ∑ i,a i=1 := by
    rw [show (∑ i,a i)=_ from total (fun q => uniform.real (s ⁻¹' {q}))]
    simp only [measureReal_def]
    rw [←ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),s.sum_range_measure_preimage_singleton]
    simp
  have ev : energy (fun i j => K t (p i) (p j)) a=(∫ q : V × V,K t (s q.1) (s q.2) ∂uniform.prod uniform) := by
    rw [testEnergy s ht,energy]
    simp only [a]
    have i (u : V) := total (fun v => uniform.real (s ⁻¹' {u})*uniform.real (s ⁻¹' {v})*K t u v)
    simp_rw [i];exact total (fun u => ∑ v∈s.range,uniform.real (s ⁻¹' {u})*uniform.real (s ⁻¹' {v})*K t u v)
  have pos : 0<energy (fun i j => K t (p i) (p j)) a := by
    have ex : ∃k,0<a k := by
      by_contra! nh
      have aa (i) : a i=0 := le_antisymm (nh i) (w _)
      simp [aa] at mass
    obtain ⟨k,hpos⟩ := ex
    have hk := Finset.mem_univ k
    unfold energy
    apply Finset.sum_pos' (fun i _ => sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (w _) (w _)) (exp_pos _).le))
    exact ⟨k,hk,Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (w _) (w _)) (exp_pos _).le) ⟨k,hk,mul_pos (mul_pos hpos hpos) (exp_pos _)⟩⟩
  refine ⟨ev ▸ pos, Or.inr ⟨_,p,a,?_,mass,pos,congrArg Inv.inv ev.symm⟩⟩
  intro i
  have hm : (e i).1 ∈ (↑s.range : Set V) := (e i).2
  rw [s.coe_range] at hm
  obtain ⟨z,hz⟩ := hm
  change (e i).1∈S
  rw [←hz];exact hS z

theorem positive_test_bound {t : ℝ} (ht : 0<t) (bd : BddAbove (ratios unitCube t)) :
    1≤magnitude unitCube t*totalEnergy t := by
  let s (n : ℕ) := SimpleFunc.approxOn id measurable_id unitCube (0:V) cube_zero n
  have sm (n : ℕ) (u : V) : s n u∈unitCube := SimpleFunc.approxOn_mem measurable_id cube_zero n u
  have lim (u : V) (hu : u∈unitCube) : Tendsto (fun n => s n u) atTop (𝓝 u) :=
    SimpleFunc.tendsto_approxOn measurable_id cube_zero (subset_closure hu)
  let F (n : ℕ) (p : V × V) := K t (s n p.1) (s n p.2)
  have conv : Tendsto (fun n => ∫ p,F n p ∂uniform.prod uniform) atTop (𝓝 (totalEnergy t)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n;apply Measurable.aestronglyMeasurable;unfold F K;fun_prop (disch := exact (s n).measurable)
    · exact integrable_const _
    · intro n;apply ae_of_all;intro p;change |exp _|≤1;rw [abs_of_pos (exp_pos _),←exp_zero];apply exp_le_exp.mpr;exact neg_nonpos.mpr (mul_nonneg ht.le dist_nonneg)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae uniform_mem,Measure.quasiMeasurePreserving_snd.ae uniform_mem] with p hp hq
      exact Real.continuous_exp.continuousAt.tendsto.comp (((lim _ hp).dist (lim _ hq)).const_mul t).neg
  apply ge_of_tendsto (conv.const_mul (magnitude unitCube t)) (Eventually.of_forall (fun n => ?_))
  obtain ⟨he,h⟩ := test_ratio (s n) (sm n) ht
  have b := le_csSup bd h
  rw [inv_eq_one_div,div_le_iff₀ he] at b
  exact b

theorem full_kernel_integrable {t : ℝ} (ht : 0<t) :
    Integrable (fun z : V => exp (-(t*‖z‖))) := by
  apply (integrable_fun_norm_addHaar volume (f := fun r => exp (-(t*r)))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (by norm_num) (by norm_num) ht
  norm_num [V,neg_mul,smul_eq_mul] at h ⊢
  exact h

theorem full_kernel_mass {t : ℝ} (ht : 0<t) :
    (∫ z : V,exp (-(t*‖z‖)))=12*π^2/t^4 := by
  rw [integral_fun_norm_addHaar volume (fun r => exp (-(t*r)))]
  have ball : (volume : Measure V).real (Metric.ball 0 1)=π^2/2 := by
    rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp [V])]
    norm_num [ENNReal.toReal_ofReal (show 0≤π^2/2 by positivity)]
  have m := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 3) (by norm_num) (by norm_num) ht
  have g : Gamma 4=6 := by convert Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  have r : t^(-(4:ℝ))=(t^4)⁻¹ := by rw [Real.rpow_neg ht.le];norm_num
  norm_num [neg_mul,g,r] at m
  simp [V,ball,smul_eq_mul,m]
  ring

theorem totalEnergy_le {t : ℝ} (ht : 0<t) : totalEnergy t≤12*π^2/t^4 := by
  have fi : Integrable (fun p : V × V => K t p.1 p.2) (uniform.prod uniform) :=
    (integrable_const (1:ℝ)).mono' (by unfold K;fun_prop) (ae_of_all _ (fun p => by
      change |exp _|≤1
      rw [abs_of_pos (exp_pos _),←exp_zero]
      exact exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht.le dist_nonneg))))
  have one (z : V) : (∫ y,K t z y ∂uniform) ≤ 12*π^2/t^4 := by
    rw [←full_kernel_mass ht, ←integral_sub_left_eq_self (fun x : V => exp (-(t*‖x‖))) volume z]
    simpa [uniform,K,dist_eq_norm] using setIntegral_le_integral (s := unitCube)
      ((full_kernel_integrable ht).comp_sub_left z) (ae_of_all _ (fun _ => (exp_pos _).le))
  unfold totalEnergy
  rw [integral_prod _ fi]
  simpa using integral_mono fi.integral_prod_left (integrable_const _) one

theorem volume_lower {t : ℝ} (ht : 0<t) (bd : BddAbove (ratios unitCube t)) :
    1/(12*π^2) ≤ magnitude unitCube t/t^4 := by
  have nonneg : 0≤magnitude unitCube t := le_csSup bd (show (0:ℝ)∈ratios unitCube t from Or.inl rfl)
  have q := (positive_test_bound ht bd).trans (mul_le_mul_of_nonneg_left (totalEnergy_le ht) nonneg)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [←mul_div_assoc,le_div_iff₀ (show 0<t^4 by positivity)] at q
  linarith

end CubeMagnitude
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped SchwartzMap FourierTransform Topology
/-- A Fourier variational upper bound for every finite test, specialized to the
dimension and normalization of the four-dimensional cube. -/
def finiteFourierBound : Prop := ∀ (S : Set V) (f : SchwartzMap V ℂ),
  (∀ x∈S,f x=1) → ∀ r∈ratios S 1,r ≤ spectral f/(12*π^2)

theorem upper_from_test (h : finiteFourierBound) {f : SchwartzMap V ℂ} (h1 : ∀ x∈unitCube,f x=1)
    {t : ℝ} (ht : 0<t) : BddAbove (ratios unitCube t) ∧
    magnitude unitCube t/t^4≤scaledSpectral f t/(12*π^2) := by
  have bound (r : ℝ) (hr : r∈ratios unitCube t) : r≤spectral (stretch f ht.ne')/(12*π^2) := by
    apply h ((t • ·) '' unitCube) (stretch f ht.ne') _ r (ratios_stretch ht hr)
    rintro _ ⟨x,hx,rfl⟩
    simpa [stretch_apply,smul_smul,ht.ne'] using h1 x hx
  refine ⟨⟨_,bound⟩,?_⟩
  have M := csSup_le (show (ratios unitCube t).Nonempty from ⟨0,Or.inl rfl⟩) (fun r hr => bound r hr)
  rw [stretch_spectral f ht] at M
  apply (div_le_iff₀ (show 0<t^4 by positivity)).mpr
  exact M.trans_eq (by ring)

theorem unitCube_limit_of_fourier_bound (h : finiteFourierBound) :
    Tendsto (fun t : ℝ => magnitude unitCube t/t^4) atTop (𝓝 (1/(12*π^2))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨f,h1,_⟩ := cutoff (show (0:ℝ)<1 by norm_num)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans_le (volume_lower ht (upper_from_test h h1 ht).1)
  · intro b hb
    let A (δ : ℝ) := (1+2*δ)^4/(12*π^2)
    have a0 : A 0=1/(12*π^2) := by simp [A]
    have hA : Continuous A := by unfold A;fun_prop
    have near := hA.continuousAt.eventually_lt (g := fun _ => b) continuousAt_const (a0 ▸ hb)
    obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff.mp near
    let δ := ε/2
    have hp : 0<δ := by dsimp [δ];positivity
    have hδ : A δ<b := sub (by rw [Real.dist_eq,sub_zero,abs_of_pos hp];dsimp [δ];linarith)
    obtain ⟨f,h1,q⟩ := cutoff hp
    have lim := (scaledSpectral_limit f).div_const (12*π^2)
    have B : (∫ x,‖f x‖^2)/(12*π^2)<b := (div_le_div_of_nonneg_right q (by positivity)).trans_lt hδ
    filter_upwards [lim.eventually_lt_const B,eventually_gt_atTop (0:ℝ)] with t lt ht
    exact (upper_from_test h h1 ht).2.trans_lt lt
end CubeMagnitude
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped FourierTransform Topology
theorem schwartz_bound : finiteFourierBound := by
  intro S f h r hr
  simpa only [spectral,weight,BoxFourier.C_four,show (((4:ℕ):ℝ)+1)/2=(5:ℝ)/2 by norm_num] using
    BoxFourier.schwartz_ratio_upper (d := 4) f h hr

/-- The finite-test magnitude of the Euclidean four-cube has leading coefficient
its volume divided by 4! times the volume of the Euclidean unit four-ball. -/
theorem unitCube_limit :
    Tendsto (fun t : ℝ => magnitude unitCube t/t^4) atTop (𝓝 (1/(12*π^2))) :=
  unitCube_limit_of_fourier_bound schwartz_bound

/-- The actual common face of the two five-dimensional boxes has the same leading coefficient. -/
theorem common_face_limit :
    Tendsto (fun t : ℝ => magnitude (prism (-1) 0 ∩ prism 0 1) t/t^4) atTop (𝓝 (1/(12*π^2))) := by
  simpa only [common_face_magnitude] using unitCube_limit
end CubeMagnitude
end

section
namespace BoxSlice
open MeasureTheory FirstMagnitude BoxSobolev CubeMagnitude Real Finset Set Topology Filter
open scoped ContDiff

/-- Smooth interpolation on eroded domains with the Fourier-normalized physical energy. -/
def SmoothInterpolation := ∀ (S : Set V), Bornology.IsBounded S → ∀ δ : ℝ,0<δ →
    ∃ u : V→ℝ,ContDiff ℝ ∞ u ∧ squareFinite u ∧
      (∀ x,(∀ y∈Metric.closedBall (0:V) δ,x-y∈S)→u x=1) ∧
      physicalEnergy u≤64*π^2*magnitude S 1

theorem compact_box (a b : Axis→ℝ) : IsCompact (box a b) := by
  let e:=PiLp.homeomorph 2 (fun _ : Axis=>ℝ)
  have eq : box a b=e ⁻¹' Icc a b := by
    ext x; change (∀ i, a i ≤ x i ∧ x i ≤ b i) ↔ ((∀ i, a i ≤ x i) ∧ ∀ i, x i ≤ b i)
    exact forall_and
  rw [eq];exact e.isCompact_preimage.mpr isCompact_Icc

theorem magnitude_lower_faces (smooth : SmoothInterpolation) {a b : Axis→ℝ} (hab : ∀k,a k<b k) {t : ℝ} (ht : 0<t) :
    t^5*volumeTerm a b+6*t^4*(∑ k,area a b k)≤64*π^2*magnitude (box a b) t := by
  let A:=fun k=>t*a k
  let B:=fun k=>t*b k
  have h:=recover_faces (a:=A) (b:=B) (fun k=>mul_lt_mul_of_pos_left (hab k) ht) (M:=64*π^2*magnitude (box A B) 1) (by
    intro δ hd
    obtain ⟨u,hu,fin,eq,bd⟩:=smooth (box A B) (compact_box _ _).isBounded δ hd
    refine ⟨u,hu,fin,fun x hx=>eq x (fun y hy=>subtract_ball hx (by simpa using hy)),bd⟩)
  simp only [A,B,volume_scale,area_scale,←mul_sum,←image_box a b ht,magn_scaled ht] at h
  linarith only [h]

theorem magnitude_estimate_of_smooth (smooth : SmoothInterpolation) {a b : Axis→ℝ} (hab : ∀k,a k<b k) :
    ∃C : ℝ,∀t : ℝ,1≤t→
      |64*π^2*magnitude (box a b) t-t^5*volumeTerm a b-6*t^4*(∑k,area a b k)|≤C*t^3 := by
  obtain ⟨C,upper⟩:=magnitude_upper_faces (fun k=>(hab k).le)
  refine ⟨C,fun t ht=>?_⟩
  rw [abs_of_nonneg (by linarith only [magnitude_lower_faces smooth hab (zero_lt_one.trans_le ht)])]
  exact upper t ht

theorem normalized_limit (smooth : SmoothInterpolation) {a b : Axis→ℝ} (hab : ∀k,a k<b k) :
    Tendsto (fun t : ℝ=>(64*π^2*magnitude (box a b) t-t^5*volumeTerm a b)/t^4) atTop (𝓝 (6*∑k,area a b k)) := by
  obtain ⟨C,bd⟩:=magnitude_estimate_of_smooth smooth hab
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) (g:=fun t : ℝ=>C*t⁻¹)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have pos:=zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs,show (64*π^2*magnitude (box a b) t-t^5*volumeTerm a b)/t^4-6*(∑k,area a b k)=
        (64*π^2*magnitude (box a b) t-t^5*volumeTerm a b-6*t^4*(∑k,area a b k))/t^4 by field_simp [pos.ne'] <;> ring,
      abs_div,abs_of_nonneg (pow_nonneg pos.le _)]
    refine (div_le_div_of_nonneg_right (bd t ht) (pow_nonneg pos.le _)).trans_eq ?_
    field_simp [pos.ne']
  · simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul C

def low (c : ℝ) : Axis→ℝ := Fin.cons c (fun _=>0)
def high (c : ℝ) : Axis→ℝ := Fin.cons c (fun _=>1)

theorem prism_box (a b : ℝ) : prism a b=box (low a) (high b) := by
  rw [prism_preimage]
  ext x
  exact forall_and.symm

theorem coord_width {a b : ℝ} (h : a<b) (k : Axis) : low a k<high b k :=
  Fin.cases (by simpa [low,high] using h) (fun _=>by simp [low,high]) k

theorem prism_values (a b : ℝ) :
    volumeTerm (low a) (high b)=b-a ∧ (∑k,area (low a) (high b) k)=1+4*(b-a) := by
  constructor
  · simp [volumeTerm,Fin.prod_univ_succ,low,high]
  · have side (i : Axis) : high b i-low a i = if i=0 then b-a else 1 := by
      refine Fin.cases (by simp [high,low]) (fun _ => by simp [high,low]) i
    have faces (k : Axis) : area (low a) (high b) k = if k=0 then 1 else b-a := by
      rw [←area_complement]; simp_rw [side]
      rw [Finset.prod_ite_eq' _ 0 (fun _ => b-a)]
      by_cases h : k=0 <;> simp [h,eq_comm]
    simp_rw [faces]
    rw [Fin.sum_univ_succ]; simp;ring

theorem cut_of_smooth (smooth : SmoothInterpolation) :
    Tendsto (fun t : ℝ=>(magnitude (prism (-1) 0 ∪ prism 0 1) t+magnitude (prism (-1) 0 ∩ prism 0 1) t
      -magnitude (prism (-1) 0) t-magnitude (prism 0 1) t)/t^4) atTop (𝓝 (-(1/(96*π^2)))) := by
  have hc:=normalized_limit smooth (coord_width (a:=0) (b:=1) (by norm_num))
  rw [(prism_values 0 1).1,(prism_values 0 1).2,←prism_box] at hc
  norm_num at hc
  have hj:=normalized_limit smooth (coord_width (a:= -1) (b:=1) (by norm_num))
  rw [(prism_values (-1) 1).1,(prism_values (-1) 1).2,←prism_box] at hj
  norm_num at hj
  have equal (t : ℝ) : magnitude (prism (-1) 0) t=magnitude (prism 0 1) t := by
    simpa using (translated_magnitude (-1) 0 1 t).symm
  simp only [prism_union,equal]
  apply BoxFaceMagnitude.cut_defect hc _ common_face_limit
  simpa only [mul_comm (2:ℝ)] using hj
end BoxSlice
end

section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter
open scoped FourierTransform InnerProductSpace ComplexConjugate SchwartzMap ContDiff
theorem phase_neg {d} (x ξ : V d) : phase (-x) ξ=conj (phase x ξ) := by
  simpa [phase_zero] using phase_sub 0 x ξ
theorem phase_comm {d} (x ξ : V d) : phase x ξ=phase ξ x := by unfold phase;rw [real_inner_comm]
theorem fourier_phase {d} (f : V d→ℂ) (x : V d) :
    𝓕 f x=∫ ξ,phase (-x) ξ*f ξ := by
  have e := Real.fourierInv_eq_fourier_neg f (-x)
  rw [neg_neg,Real.fourierInv_eq'] at e;exact e.symm
theorem fourierInv_phase {d} (f : V d→ℂ) (x : V d) :
    𝓕⁻ f x=∫ ξ,phase x ξ*f ξ := by rw [Real.fourierInv_eq'];rfl
theorem fourier_convolve {d} (q η : V d→ℂ) (hq : Integrable q) (hη : Integrable η) (x : V d) :
    𝓕 (fun ξ => q ξ * 𝓕⁻ η ξ) x = ∫ y, η y * 𝓕 q (x-y) := by
  let F := fun (ξ y : V d) => (phase (-x) ξ*q ξ)*(phase ξ y*η y)
  have hf : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (hq.norm.mul_prod hη.norm).mono'
    · exact ((phase_measurable (-x)).aestronglyMeasurable.comp_fst.mul hq.aestronglyMeasurable.comp_fst).mul
        ((by unfold phase;fun_prop : Measurable (fun p : V d×V d => phase p.1 p.2)).aestronglyMeasurable.mul hη.aestronglyMeasurable.comp_snd)
    · exact ae_of_all _ fun p => by simp [F,Function.uncurry,norm_mul,phase_norm]
  rw [fourier_phase]
  calc
    _ = ∫ ξ, ∫ y,F ξ y := by
      apply integral_congr_ae;filter_upwards with ξ
      unfold F;rw [fourierInv_phase,integral_const_mul];ring
    _ = ∫ y, ∫ ξ,F ξ y := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae;filter_upwards with y
      rw [fourier_phase,←integral_const_mul]
      apply integral_congr_ae;filter_upwards with ξ
      unfold F
      rw [show -(x-y)=y-x by abel,phase_sub,phase_neg,phase_comm ξ y]
      ring
theorem exists_normalized_mollifier {d : ℕ} {δ : ℝ} (hδ : 0<δ) :
    ∃ η : V d→ℝ, (ContDiff ℝ ∞ η) ∧ HasCompactSupport η ∧ (∀ x,0≤η x) ∧
      (∫ x, η x)=1 ∧ Function.support η⊆Metric.closedBall 0 δ := by
  let b : ContDiffBump (0 : V d) := ⟨δ/2,δ,by positivity,by linarith⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,b.nonneg_normed,b.integral_normed,?_⟩
  rw [b.support_normed_eq];exact Metric.ball_subset_closedBall
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter FourierTransform VectorFourier
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff
def signedField {d j} (i : Fin j→Fin d) (q : V d→ℂ) (ξ : V d) : ℂ :=
  (-1)^j*multiplier i ξ*q ξ
theorem signedField_norm {d j} (i : Fin j→Fin d) (q : V d→ℂ) (ξ : V d) :
    ‖signedField i q ξ‖=‖multiplier i ξ*q ξ‖ := by simp [signedField,norm_mul]
theorem powCoord {d j} (i : Fin j→Fin d) (q : V d→ℂ) (ξ : V d) :
    fourierPowSMulRight (innerSL ℝ) q ξ j (fun k => BoxSobolev.unit d (i k))=signedField i q ξ := by
  have eq (k : Fin j) : (innerSL ℝ ξ) (BoxSobolev.unit d (i k))=ξ (i k) := by
    change inner ℝ ξ (EuclideanSpace.single (i k) 1)=_;simp [EuclideanSpace.inner_single_right]
  simp only [fourierPowSMulRight_apply,eq,
    mul_one,map_one,smul_eq_mul,Complex.real_smul,Complex.ofReal_prod,signedField,multiplier]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp_rw [show ∀ a : ℂ,(2*↑π*a)*I=(2*↑π*I)*a by intro a;ring,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [neg_eq_neg_one_mul (2*↑π*I),mul_pow];ring
theorem multiplier_le {d j} (i : Fin j→Fin d) (hj : j≤3) (ξ : V d) :
    ‖multiplier i ξ‖^2 ≤ (base ξ)^3 := by
  calc
    _ ≤ ∑ k : Fin j→Fin d, ‖multiplier k ξ‖^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖multiplier k ξ‖) (Finset.mem_univ i)
    _ = _ := sum_multiplier ξ
    _ ≤ (base ξ)^j := pow_le_pow_left₀ (by positivity) (by unfold base;linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by unfold base;exact le_add_of_nonneg_right (by positivity)) hj
theorem coordinate_fourier {d j} (i : Fin j→Fin d) (q : V d→ℂ) (hq : AEStronglyMeasurable q)
    (hm : ∀ n : ℕ,Integrable (fun v => ‖v‖^n*‖q v‖)) :
    BoxSobolev.coordinateDerivative (𝓕 q) i=𝓕 (signedField i q) := by
  ext1 x
  unfold BoxSobolev.coordinateDerivative
  rw [Real.iteratedFDeriv_fourier (N:=⊤) (fun n _ => hm n) hq (by simp),
    Real.fourier_continuousMultilinearMap_apply (integrable_fourierPowSMulRight _ (hm j) hq)]
  simp only [powCoord]
theorem smooth_energy {d} (q : V d→ℂ) (hq : AEStronglyMeasurable q)
    (hm : ∀ n : ℕ,Integrable (fun v => ‖v‖^n*‖q v‖)) (hw : Integrable (fun ξ => (base ξ)^3*‖q ξ‖^2)) :
    ContDiff ℝ ∞ (fun x => (𝓕 q x).re) ∧
    (∀ j≤3,∀ i : Fin j→Fin d, Integrable (fun x => ‖BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x‖^2)) ∧
    BoxSobolev.physicalEnergy (fun x => (𝓕 q x).re) ≤ ∫ ξ,(base ξ)^3*‖q ξ‖^2 := by
  have smooth : ContDiff ℝ ∞ (𝓕 q) := Real.contDiff_fourier (fun n _ => hm n)
  have eq (j : ℕ) (i : Fin j→Fin d) (x : V d) :
      BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x=(𝓕 (signedField i q) x).re := by
    rw [←coordinate_fourier i q hq hm]
    change iteratedFDeriv ℝ j (Complex.reCLM ∘ 𝓕 q) x _=_
    rw [Complex.reCLM.iteratedFDeriv_comp_left smooth.contDiffAt (by simp)];rfl
  have one (j : ℕ) (hj : j≤3) (i : Fin j→Fin d) :
      Integrable (fun ξ => ‖multiplier i ξ*q ξ‖^2) ∧
      Integrable (fun x => ‖BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x‖^2) ∧
      (∫ x, ‖BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x‖^2) ≤ ∫ ξ,‖multiplier i ξ*q ξ‖^2 := by
    have ha : AEStronglyMeasurable (signedField i q) :=
      ((by unfold multiplier;fun_prop : Measurable (fun ξ : V d => (-1:ℂ)^j*multiplier i ξ)).aestronglyMeasurable.mul hq)
    have h₁ : Integrable (signedField i q) := by
      have t := integrable_fourierPowSMulRight (innerSL ℝ) (hm j) hq
      simpa only [ContinuousMultilinearMap.apply_apply,powCoord] using (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V d) ℂ (fun k => BoxSobolev.unit d (i k))).integrable_comp t
    have hi : Integrable (fun ξ => ‖signedField i q ξ‖^2) := by
      apply hw.mono' (ha.norm.pow 2)
      exact ae_of_all _ fun ξ => by
        change ‖‖signedField i q ξ‖^2‖≤_
        rw [Real.norm_of_nonneg (sq_nonneg _),signedField_norm,norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (multiplier_le i hj ξ) (sq_nonneg _)
    obtain ⟨h₂,he⟩ := classical_plancherel _ h₁ ((memLp_two_iff_integrable_sq_norm ha).mpr hi)
    have ht := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
    have dom (x : V d) : ‖(𝓕 (signedField i q) x).re‖^2≤‖𝓕 (signedField i q) x‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _
    have hsmall : Integrable (fun x => ‖(𝓕 (signedField i q) x).re‖^2) :=
      ht.mono' ((Complex.continuous_re.comp_aestronglyMeasurable h₂.aestronglyMeasurable).norm.pow 2)
        (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using dom x)
    simp_rw [eq]
    simp only [signedField_norm] at hi he
    exact ⟨hi,hsmall,(integral_mono hsmall ht dom).trans_eq he⟩
  refine ⟨Complex.reCLM.contDiff.comp smooth,fun j hj i => (one j hj i).2.1,?_⟩
  rw [(weighted_energy q (fun j hj i => (one j hj i).1)).2,BoxSobolev.physicalEnergy]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (one j (by simp at hj;omega) i).2.2) (Nat.cast_nonneg _)
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter FourierTransform
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff
theorem bounded_interpolator {d} {S : Set (V d)} (hs : Bornology.IsBounded S) :
    ∃ v : H d, interpolate feature S v := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs
  let b : ContDiffBump (0 : V d) := ⟨max r 1,max r 1+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),by linarith⟩
  let g : SchwartzMap (V d) ℂ := (b.hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f := 𝓕 g
  have h := schwartz_spectrum f
  refine ⟨h.toLp _,fun x hx => ?_⟩
  rw [vec_eval f.integrable h]
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  rw [show 𝓕⁻ (f : V d→ℂ) x=g x from congrFun inv x]
  change b x=1
  exact b.one_of_mem_closedBall ((Metric.closedBall_subset_closedBall (le_max_left r 1)) (hr hx))

/-- Exact spectral capacity for the magnitude supremum over signed finite tests. -/
theorem fourier_capacity {d} {S : Set (V d)} (hs : Bornology.IsBounded S) :
    ∃ f : V d→ℂ, Integrable f ∧ MemLp (spectrumVec f) 2 ∧
      (∀ x∈S,(𝓕⁻ f x).re=1) ∧ FirstMagnitude.magnitude S 1=FourierEnergy f ∧
      ∀ g : V d→ℂ, Integrable g → MemLp (spectrumVec g) 2 →
        (∀ x∈S,(𝓕⁻ g x).re=1) → FourierEnergy f≤FourierEnergy g := by
  obtain ⟨v,onS,eq,minimal⟩ := spectral_minimizer S (bounded_interpolator hs)
  let f := spectralDensity v
  have ae := spectrum_density_ae v
  have h := (memLp_congr_ae ae).mpr (Lp.memLp v)
  have id : h.toLp _=v := Lp.ext (h.coeFn_toLp.trans ae)
  have E : ‖v‖^2=FourierEnergy f := id ▸ vec_norm h
  refine ⟨f,density_integrable v,h,fun x hx => (density_eval v x).trans (onS x hx),eq.trans E,?_⟩
  intro g hg h₂ hS
  exact E.symm.le.trans ((minimal (h₂.toLp _) (fun x hx => (vec_eval hg h₂ x).trans (hS x hx))).trans_eq (vec_norm h₂))

theorem neg_integrable {d} {E : Type*} [NormedAddCommGroup E] {f : V d→E} (hf : Integrable f) :
    Integrable (fun ξ => f (-ξ)) := (Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg |>.mpr hf

theorem density_energy {d} (v : H d) : (∫ ξ,‖v ξ‖^2) = ‖v‖^2 := by
  rw [←@real_inner_self_eq_norm_sq (H d) _ _ _,MeasureTheory.L2.inner_def]
  simp [real_inner_self_eq_norm_sq]
theorem smooth_interpolator {S : Set (V 5)} (hs : Bornology.IsBounded S) {δ : ℝ} (hδ : 0<δ) :
    ∃ u : V 5→ℝ, ContDiff ℝ ∞ u ∧
      (∀ x, (∀ y ∈ Metric.closedBall 0 δ, x-y∈S) → u x=1) ∧
      (∀ j≤3,∀ i : Fin j→Fin 5, Integrable (fun x => ‖BoxSobolev.coordinateDerivative u i x‖^2)) ∧
      BoxSobolev.physicalEnergy u≤64*π^2*FirstMagnitude.magnitude S 1 := by
  obtain ⟨v,hv,mag,_⟩ := spectral_minimizer S (bounded_interpolator hs)
  obtain ⟨η,ηd,ηc,ηp,ηi,ηs⟩ := exists_normalized_mollifier (d:=5) hδ
  let G : SchwartzMap (V 5) ℂ := (ηc.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ηd)
  let g := 𝓕⁻ G
  let q := fun ξ : V 5 => spectralDensity v (-ξ)
  let f := fun ξ : V 5 => q ξ*g ξ
  have q₁ : Integrable q := neg_integrable (density_integrable v)
  have fm : AEStronglyMeasurable f := q₁.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable
  have m₁ (n : ℕ) : Integrable (fun ξ => ‖ξ‖^n*‖f ξ‖) := by
    apply (q₁.norm.const_mul (SchwartzMap.seminorm ℝ n 0 g)).mono'
      (((continuous_norm.pow n).aestronglyMeasurable).mul fm.norm)
    exact ae_of_all _ fun ξ => by
      change ‖‖ξ‖^n*‖f ξ‖‖≤_
      rw [Real.norm_of_nonneg (by positivity),show ‖f ξ‖=‖q ξ‖*‖g ξ‖ from norm_mul _ _]
      nlinarith only [mul_le_mul_of_nonneg_right (SchwartzMap.norm_pow_mul_le_seminorm ℝ g n ξ) (norm_nonneg (q ξ))]
  have gcoe (ξ : V 5) : g ξ=𝓕⁻ (G : V 5→ℂ) ξ := congrFun (SchwartzMap.fourierInv_coe G) ξ
  have gbound (ξ : V 5) : ‖g ξ‖≤1 := by
    rw [gcoe]
    rw [Real.fourierInv_eq_fourier_neg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
    calc
      _ = ∫ x, η x := integral_congr_ae (ae_of_all _ fun x => by change ‖(η x:ℂ)‖=η x;simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ηp x)])
      _ = _ := ηi
  have v₂ := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have hi := (neg_integrable v₂).const_mul (C 5)
  have dom (ξ : V 5) : (base ξ)^3*‖f ξ‖^2 ≤ C 5*‖v (-ξ)‖^2 := by
    have hw : (base ξ)^3*w (-ξ)=C 5 := by
      unfold w;rw [show -(((5:ℕ)+1:ℝ)/2)=-(3:ℝ) by norm_num,Real.rpow_neg (base_pos _).le,show (base (-ξ))^(3:ℝ)=(base (-ξ))^3 from Real.rpow_natCast _ 3]
      rw [show base (-ξ)=base ξ by simp [base]];field_simp [(base_pos ξ).ne']
    have z : ‖q ξ‖^2=w (-ξ)*‖v (-ξ)‖^2 := by
      simp [q,spectralDensity,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le]
    rw [show ‖f ξ‖=‖q ξ‖*‖g ξ‖ from norm_mul _ _,mul_pow,z,←mul_assoc,←mul_assoc,hw]
    exact mul_le_of_le_one_right (by positivity [C_pos 5]) (by nlinarith only [sq_nonneg (1-‖g ξ‖),mul_le_mul_of_nonneg_right (gbound ξ) (norm_nonneg (g ξ)),gbound ξ])
  have hfin : Integrable (fun ξ => (base ξ)^3*‖f ξ‖^2) :=
    hi.mono' (((by unfold base;fun_prop : Measurable (fun ξ : V 5 => (base ξ)^3)).aestronglyMeasurable).mul (fm.norm.pow 2))
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity [base_pos ξ])];exact dom ξ)
  obtain ⟨us,u₂,ue⟩ := smooth_energy f fm m₁ hfin
  refine ⟨_,us,?_,u₂,ue.trans ?_⟩
  · intro x hx
    have eq := fourier_convolve q G q₁ G.integrable x
    simp_rw [←gcoe] at eq
    change 𝓕 f x=_ at eq
    rw [eq]
    have hval (y : V 5) : (𝓕 q (x-y)).re=inner ℝ v (feature (x-y)) := by
      rw [←Real.fourierInv_eq_fourier_comp_neg (spectralDensity v)];exact density_eval _ _
    have sub (y : V 5) : (G y * 𝓕 q (x-y)).re=η y := by
      change ((η y:ℂ)*_).re=η y
      rw [Complex.re_ofReal_mul,hval]
      by_cases h : η y=0
      · simp [h]
      · rw [hv _ (hx y (ηs h)),mul_one]
    have Fint : Integrable (fun y => G y*𝓕 q (x-y)) := by
      have qc : Continuous (𝓕 q) := by
        rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr q₁)]
        exact (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr q₁).toLp).continuous
      apply (G.integrable.norm.mul_const (∫ ξ, ‖q ξ‖)).mono' (G.continuous.mul (qc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact ae_of_all _ fun y => by change ‖G y*𝓕 q (x-y)‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm q _) (norm_nonneg _)
    change RCLike.re (∫ y,G y*𝓕 q (x-y))=1
    rw [←integral_re Fint];simpa only [show ∀ z : ℂ,RCLike.re z=z.re from fun _ => rfl,sub] using ηi
  · rw [mag,←C_five]
    calc
      _ ≤ ∫ ξ, C 5*‖v (-ξ)‖^2 := integral_mono hfin hi dom
      _ = _ := by rw [integral_const_mul,integral_neg_eq_self (fun ξ : V 5 => ‖v ξ‖^2) volume,density_energy]
end BoxFourier
end

section
namespace BoxSlice
open MeasureTheory FirstMagnitude CubeMagnitude Real Finset Set Topology Filter

theorem smooth_interpolation : SmoothInterpolation := by
  intro S hs δ hd
  obtain ⟨u,d,eq,fin,bd⟩:=BoxFourier.smooth_interpolator hs hd
  exact ⟨u,d,fun j hj w=>by simpa only [Real.norm_eq_abs,sq_abs] using fin j hj w,eq,bd⟩

/-- The five-dimensional magnitude of every axis-aligned box of positive volume
has its full leading and face terms, with remainder bounded by a constant times t³. -/
theorem magnitude_box {a b : Axis→ℝ} (width : ∀k,a k<b k) :
    ∃C : ℝ,∀t : ℝ,1≤t→
      |64*π^2*magnitude (box a b) t-t^5*volumeTerm a b-6*t^4*(∑k,area a b k)|≤C*t^3 :=
  magnitude_estimate_of_smooth smooth_interpolation width

/-- The limit in the original manuscript, with the two actual adjacent compact convex
boxes, their union and their four-dimensional common face. -/
theorem adjacent_boxes :
    Tendsto (fun t : ℝ=>(magnitude (prism (-1) 0 ∪ prism 0 1) t+magnitude (prism (-1) 0 ∩ prism 0 1) t
      -magnitude (prism (-1) 0) t-magnitude (prism 0 1) t)/t^4) atTop (𝓝 (-(1/(96*π^2)))) :=
  cut_of_smooth smooth_interpolation

theorem counterexample : ∃ A B : Set V, IsCompact A ∧ IsCompact B ∧ Convex ℝ A ∧ Convex ℝ B ∧ Convex ℝ (A∪B) ∧
    Tendsto (fun t : ℝ=>magnitude (A∪B) t+magnitude (A∩B) t-magnitude A t-magnitude B t) atTop atBot := by
  refine ⟨prism (-1) 0,prism 0 1,prism_compact _ _,prism_compact _ _,prism_convex _ _,prism_convex _ _,?_,?_⟩
  · rw [prism_union];exact prism_convex _ _
  · have lim:=(tendsto_pow_atTop (α:=ℝ) (by decide : (4:ℕ)≠0)).atTop_mul_neg (neg_lt_zero.mpr (by positivity : 0<1/(96*π^2))) adjacent_boxes
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne']
end BoxSlice
end
