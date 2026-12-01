module
public import SolvedProblems.BoxFourierGaussian
@[expose] public section
noncomputable section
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
