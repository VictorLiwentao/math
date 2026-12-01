module
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
noncomputable section
namespace NagyStable
open MeasureTheory ProbabilityTheory Set Complex
open scoped FourierTransform
def spectral (t : ℝ) : ℂ := (Real.exp (-2*Real.pi*|t|) : ℝ)

theorem spectral_int : Integrable spectral := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  have plus : EqOn spectral (fun t : ℝ => exp ((-a : ℂ)*t)) (Ioi 0) := by
    intro t ht; simp [spectral,a,abs_of_pos ht,Complex.ofReal_exp]
  have minus : EqOn spectral (fun t : ℝ => exp ((a : ℂ)*t)) (Iic 0) := by
    intro t ht; simp [spectral,a,abs_of_nonpos ht,Complex.ofReal_exp]
  apply (integrableOn_univ.mp ?_)
  rw [←Ioi_union_Iic (a:=0),integrableOn_union]
  refine ⟨(integrableOn_congr_fun plus measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi ?_ _),
    (integrableOn_congr_fun minus measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic ?_ _)⟩ <;> simp [ha]

theorem cauchy_spectral (w : ℝ) : 𝓕 spectral w = (cauchyPDFReal 0 1 w : ℝ) := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  let h := fun t : ℝ => exp ((↑(-2*Real.pi*t*w))*I) • spectral t
  let A := (a:ℂ)*(1-w*I)
  let B := -(a:ℂ)*(1+w*I)
  have pa : 0<A.re := by simpa [A] using ha
  have pb : B.re<0 := by simpa [B] using (neg_neg_of_pos ha)
  have ip (t : ℝ) (ht : t∈Ioi 0) : h t=exp (B*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_pos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold B a; push_cast; ring
  have im (t : ℝ) (ht : t∈Iic 0) : h t=exp (A*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_nonpos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold A a; push_cast; ring
  have hi : Integrable h := by
    apply integrableOn_univ.mp
    rw [←Ioi_union_Iic (a:=0),integrableOn_union]
    exact ⟨(integrableOn_congr_fun ip measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi pb _),
      (integrableOn_congr_fun im measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic pa _)⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t,h t)=_
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,setIntegral_congr_fun measurableSet_Ioi ip,
    setIntegral_congr_fun measurableSet_Iic im,integral_exp_mul_complex_Ioi pb,integral_exp_mul_complex_Iic pa]
  have hA : A≠0 := fun e => by rw [e] at pa; exact lt_irrefl 0 pa
  have hB : B≠0 := fun e => by rw [e] at pb; exact lt_irrefl 0 pb
  have hw : (w:ℂ)^2+1 ≠ 0 := by exact_mod_cast (by positivity : w^2+1≠0)
  simp only [ofReal_zero,mul_zero,exp_zero,cauchyPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow,ofReal_mul,ofReal_inv,ofReal_add,ofReal_pow,ofReal_one]
  field_simp [hA,hB,hw,Real.pi_ne_zero]
  unfold A B a; push_cast
  ring_nf; simp [I_sq] <;> ring

theorem char_cauchy (t : ℝ) : charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|) : ℝ) := by
  let f := fun x : ℝ => (cauchyPDFReal 0 1 x : ℂ)
  have ff : 𝓕 spectral=f := funext cauchy_spectral
  have if' : Integrable f := (integrable_cauchyPDFReal 0).ofReal
  have cont : Continuous spectral := by unfold spectral; fun_prop
  have inv := congrFun (cont.fourierInv_fourier_eq spectral_int (ff ▸ if')) (t/(2*Real.pi))
  rw [ff,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at inv
  rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ,exp (↑(-2*Real.pi*x* -(t/(2*Real.pi))) * I) • f x := by
      apply integral_congr_ae; filter_upwards with x
      rw [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos _ one_ne_zero x).le]
      simp only [f,Complex.real_smul,smul_eq_mul]
      have e : -2*Real.pi*x* -(t/(2*Real.pi))=t*x := by field_simp
      rw [e]; push_cast; ring_nf
    _ = spectral (t/(2*Real.pi)) := inv
    _ = _ := by
      unfold spectral
      rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
      congr 2; field_simp

end NagyStable
