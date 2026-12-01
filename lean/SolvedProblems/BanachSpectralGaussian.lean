module

public import SolvedProblems.BanachSpectralQuadrature
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Finset Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}
abbrev GaussSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem gaussian_positive_integral (a : ℝ) (ha : 0<a) :
    0 < ∫ x : GaussSpace d, exp (-a*‖x‖^2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  positivity

theorem gaussian_quadratic_integral (q : GaussSpace d → ℝ) (cq : Continuous q)
    (bound : ∀ x, |q x|≤1) {a : ℝ} (ha : 0<a) :
    (∫ z : GaussSpace d × GaussSpace d,
      exp (-a*‖z.1‖^2)*exp (-a*‖z.2‖^2)*q (z.1-z.2) ∂volume.prod volume) =
      (∫ y : GaussSpace d, exp (-(2*a)*‖y‖^2))*(∫ x, q x*exp (-(a/2)*‖x‖^2)) := by
  let V := GaussSpace d
  let G (x : V) := exp (-a*‖x‖^2)
  let A (z : V×V) := (G z.1*G z.2)*q (z.1-z.2)
  let T (z : V×V) := (z.1+z.2,z.2)
  have cp : Continuous A := by unfold A G; fun_prop
  have hG : Integrable G := .of_integral_ne_zero (gaussian_positive_integral a ha).ne'
  have hA : Integrable A (volume.prod volume) := by
    apply (hG.mul_prod hG).abs.mono' cp.aestronglyMeasurable
    filter_upwards with z
    simpa only [A,Real.norm_eq_abs,abs_mul,mul_one] using
      mul_le_mul_of_nonneg_left (bound (z.1-z.2)) (abs_nonneg (G z.1*G z.2))
  have hm : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod volume volume
  have shift (x y : V) :
      ‖x+y‖^2+‖y‖^2 = 2*‖(1/2:ℝ) • x+y‖^2+‖x‖^2/2 := by
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_left]
    norm_num
    ring
  have factor (x y : V) :
      A (T (x,y)) = (q x*exp (-(a/2)*‖x‖^2))*exp (-(2*a)*‖(1/2:ℝ) • x+y‖^2) := by
    dsimp [T,A,G]
    rw [add_sub_cancel_right]
    rw [←exp_add,mul_comm (exp _) (q x),mul_assoc,←exp_add]
    congr 2
    nlinarith only [congrArg (fun t : ℝ => -a*t) (shift x y)]
  change (∫ z, A z ∂volume.prod volume) = _
  calc
    _ = ∫ z, A (T z) ∂volume.prod volume := by
      rw [← integral_map hm.measurable.aemeasurable cp.aestronglyMeasurable,hm.map_eq]
    _ = ∫ x, ∫ y, A (T (x,y)) := integral_prod _ (hm.integrable_comp_of_integrable hA)
    _ = _ := by
      simp_rw [factor,integral_const_mul]
      simp_rw [integral_add_left_eq_self (μ:=(volume : Measure V))
        (f:=fun y : V => exp (-(2*a)*‖y‖^2))]
      rw [integral_mul_const,mul_comm]

theorem pd_integral_nonneg (q : GaussSpace d → ℝ) (cq : Continuous q)
    (iq : Integrable q) (bound : ∀ x, |q x| ≤ 1)
    (pd : ∀ (n : ℕ) (p : Fin n → GaussSpace d) (a : Fin n → ℝ),
      0 ≤ ∑ i,∑ j,a i*a j*q (p i-p j)) :
    0 ≤ ∫ x,q x := by
  have trial (a : ℝ) (ha : 0<a) : 0 ≤ ∫ x, q x*exp (-(a/2)*‖x‖^2) := by
    have raw := integral_quadratic_positive q cq bound pd (fun x => exp (-a*‖x‖^2))
      (.of_integral_ne_zero (gaussian_positive_integral a ha).ne')
    rw [gaussian_quadratic_integral q cq bound ha] at raw
    exact nonneg_of_mul_nonneg_right raw (gaussian_positive_integral _ (by positivity))
  let a (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ap (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have az : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have conv := tendsto_integral_of_dominated_convergence
    (F:=fun n x => q x*exp (-(a n/2)*‖x‖^2)) (f:=q) (bound:=fun x => |q x|) (fun n => by fun_prop) iq.abs (fun n => .of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul,abs_exp]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [ap n]) (sq_nonneg _)))
    (.of_forall fun x => by
      have L := (az.div_const 2).neg.mul_const (‖x‖^2)
      simpa only [Function.comp_apply,zero_div,neg_zero,zero_mul,exp_zero,mul_one] using
        (Real.continuous_exp.continuousAt.tendsto.comp L).const_mul (q x))
  exact ge_of_tendsto' conv (fun n => trial _ (ap n))

end BanachMagnitude
