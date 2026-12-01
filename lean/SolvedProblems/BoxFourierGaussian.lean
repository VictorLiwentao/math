module
public import SolvedProblems.BanachEllipsoidMagnitude
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
@[expose] public section
noncomputable section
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
