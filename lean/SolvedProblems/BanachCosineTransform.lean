module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Filter Topology Real
open scoped FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem cosine_transform_of_even (f : V → ℝ) (hf : Integrable f) (hc : Continuous f)
    (even : ∀ x, f (-x)=f x) (u : V) :
    𝓕 (fun x => ((f x):ℂ)) u = ((∫ x,f x*cos (2*π*inner ℝ x u) : ℝ):ℂ) := by
  let b (x : V) := -2*π*inner ℝ x u
  let G (x : V) := Complex.exp ((b x:ℂ)*Complex.I)*(f x:ℂ)
  have hi : Integrable G := by
    apply hf.abs.mono' (by unfold G b; fun_prop)
    filter_upwards with x
    simp [G,Complex.norm_exp_ofReal_mul_I,Real.norm_eq_abs]
  have realPart (x : V) : (G x).re=f x*cos (2*π*inner ℝ x u) := by
    simp only [G,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re]
    simp [b,mul_comm (f x)]
  have imagPart (x : V) : (G x).im=f x*sin (b x) := by
    simp [G,Complex.mul_im,Complex.exp_ofReal_mul_I_im,mul_comm (f x)]
  let I (x : V) := f x*sin (b x)
  have odd (x : V) : I (-x) = -I x := by
    simp [I,b,inner_neg_left,even]
  have hodd := integral_neg_eq_self I volume
  simp_rw [odd,integral_neg] at hodd
  rw [Real.fourier_eq']
  change (∫ x,G x) = _
  apply Complex.ext
  · change RCLike.re (∫ x,G x) = _
    rw [←integral_re hi]
    simpa only [RCLike.re_eq_complex_re,realPart,Complex.ofReal_re]
  · change RCLike.im (∫ x,G x) = _
    rw [←integral_im hi]
    simp only [RCLike.im_eq_complex_im,imagPart,Complex.ofReal_im]
    change (∫ x,I x)=0
    linarith

end BanachMagnitude
