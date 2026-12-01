module

public import SolvedProblems.FirstVariationSecondMoment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
namespace RectangleDirections
open Real MeasureTheory Set intervalIntegral
open scoped Real
abbrev h := π/3
def proj (s : ℝ) (z : ℂ) := z.re*cos s+z.im*sin s

theorem proj_sub (s : ℝ) (x y : ℂ) : proj s (x-y)=proj s x-proj s y := by simp [proj];ring
theorem proj_polar (s : ℝ) (x : ℂ) : proj s x=‖x‖*cos (s-x.arg) := by
  rw [cos_sub,mul_add,←mul_assoc,←mul_assoc]
  unfold proj
  nlinarith only [congrArg (fun z : ℝ => z*cos s) (Complex.norm_mul_cos_arg x),congrArg (fun z : ℝ => z*sin s) (Complex.norm_mul_sin_arg x)]
theorem proj_shift (s : ℝ) (x : ℂ) : proj (s+π) x= -proj s x := by simp [proj];ring

theorem integral_abs_cos (t : ℝ) : (∫ s in t..t+π, |cos s|)=2 := by
  have period : Function.Periodic (fun s : ℝ => |cos s|) π := fun s => by simp
  rw [period.intervalIntegral_add_eq t (-(π/2)),show -(π/2)+π=π/2 by ring]
  have eq : (∫ s in -(π/2)..π/2, |cos s|)=∫ s in -(π/2)..π/2,cos s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have m : s∈Icc (-(π/2)) (π/2) := by simpa [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] using hs
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc (by simpa [neg_div] using m))
  norm_num [eq,integral_cos]

theorem absolute_average (z : ℂ) : (∫ s in (0:ℝ)..π, |proj s z|)=2*‖z‖ := by
  simp_rw [proj_polar,abs_mul,abs_of_nonneg (norm_nonneg _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (f:=fun s=>|cos s|)]
  have h := integral_abs_cos (0-z.arg)
  rw [show π-z.arg=0-z.arg+π by ring,h,mul_comm]

theorem three_projections (z : ℂ) :
    (∫ s in (0:ℝ)..h, abs (proj s z)+abs (proj (s+2*h) z)+abs (proj (s-2*h) z))=2*‖z‖ := by
  let f (s : ℝ) := abs (proj s z)
  have cf : Continuous f := by unfold f proj;fun_prop
  have same (s : ℝ) : f (s-2*h)=f (s+h) := by
    have eq : s+h=(s-2*h)+π := by dsimp [h];ring
    simp [f,eq,proj_shift]
  change (∫ s in (0:ℝ)..h,f s+f (s+2*h)+f (s-2*h))=_
  simp_rw [same]
  have ca (d : ℝ) : Continuous (fun s => f (s+d)) := cf.comp (continuous_id.add continuous_const)
  have cb : Continuous (fun s => f s+f (s+2*h)) := cf.add (ca _)
  rw [intervalIntegral.integral_add (cb.intervalIntegrable ..) ((ca h).intervalIntegrable ..),
    intervalIntegral.integral_add (cf.intervalIntegrable ..) ((ca _).intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  have t1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 h) (cf.intervalIntegrable h (h+h))
  have t2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (h+h)) (cf.intervalIntegrable (h+h) π)
  rw [show h+2*h=π by dsimp [h];ring,show 2*h=h+h by ring]
  linarith only [t1,t2,absolute_average z]

def hi (s : ℝ) := cos s
def lo (s : ℝ) := cos (s+2*h)
def mid (s : ℝ) := (hi s+lo s)/2
def width (s : ℝ) := hi s-lo s

theorem cos_two_h : cos (2*h)= -(1/2:ℝ) := by
  rw [show 2*h=π-π/3 by dsimp [h];ring,cos_pi_sub,cos_pi_div_three]
theorem sin_two_h : sin (2*h)=sqrt 3/2 := by
  rw [show 2*h=π-π/3 by dsimp [h];ring,sin_pi_sub,sin_pi_div_three]
theorem mid_eq (s : ℝ) : mid s=cos (s+h)/2 := by
  simp [mid,hi,lo,cos_add,cos_two_h,sin_two_h,h,cos_pi_div_three,sin_pi_div_three]
  ring

theorem vertex_order {s : ℝ} (hs : s∈Icc 0 h) :
    lo s≤cos (s-2*h) ∧ cos (s-2*h)≤hi s ∧ lo s<hi s := by
  have p := pi_pos
  have a : s≤2*h := by dsimp [h] at *;linarith [hs.2]
  have b : 0≤s := hs.1
  have c : s+2*h≤π := by dsimp [h] at *;linarith [hs.2]
  have l := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr a) c (show 2*h-s≤s+2*h by linarith)
  have m := cos_le_cos_of_nonneg_of_le_pi b (by dsimp [h] at *;linarith : 2*h-s≤π) (show s≤2*h-s by linarith [hs.2])
  have r := strictAntiOn_cos (show s∈Icc 0 π from ⟨b,by dsimp [h] at *;linarith [hs.2]⟩) (show s+2*h∈Icc 0 π from ⟨by dsimp [h];linarith,c⟩) (show s<s+2*h by dsimp [h];linarith)
  rw [←cos_neg (s-2*h),neg_sub]
  exact ⟨l,m,r⟩

theorem width_le (s : ℝ) : width s≤sqrt 3 := by
  have e : width s=sqrt 3*sin (s+h) := by
    simp only [width,hi,lo,cos_add,cos_two_h,sin_two_h,sin_add,h,cos_pi_div_three,sin_pi_div_three]
    nlinarith only [congrArg (fun r : ℝ => r*cos s) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))]
  rw [e]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one _)

theorem integrated_width : (∫ s in (0:ℝ)..h,width s)=sqrt 3 := by
  unfold width hi lo
  have c : Continuous (fun s : ℝ => cos (s+2*h)) := by fun_prop
  rw [intervalIntegral.integral_sub (continuous_cos.intervalIntegrable ..) (c.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right,integral_cos,integral_cos]
  rw [show h+2*h=π by dsimp [h];ring]
  simp [h,sin_pi_div_three,sin_two_h]

theorem integrated_mid : (∫ s in (0:ℝ)..h,(mid s)^2)=π/24-sqrt 3/16 := by
  simp_rw [mid_eq,div_pow]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_add_right (f:=fun s => (cos s)^2),integral_cos_sq]
  simp only [zero_add,←two_mul,cos_two_h,sin_two_h,h,cos_pi_div_three,sin_pi_div_three]
  ring
end RectangleDirections
