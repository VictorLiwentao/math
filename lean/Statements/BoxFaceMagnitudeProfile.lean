module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section
noncomputable section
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
