import DMM.AnalyticNonzero
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.TietzeExtension

/-! Distributional Laplacian of a continuous function, evaluated on
a translated reflected test function via differentiation under the integral. -/
noncomputable section
namespace DMM
open Filter Topology Set Function MeasureTheory ContinuousLinearMap Metric InnerProductSpace
open scoped ContDiff Convolution Laplacian

def smoothAverage (f g : ℂ → ℝ) : ℂ → ℝ :=
  f ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip,volume] g

lemma second_integral {f g : ℂ → ℝ} (hf : Continuous f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (x v : ℂ) :
    fderiv ℝ (fderiv ℝ (smoothAverage f g)) x v v =
      ∫ y, f y * fderiv ℝ (fderiv ℝ g) (x-y) v v ∧
    Integrable (fun y => f y * fderiv ℝ (fderiv ℝ g) (x-y) v v) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (lsmul ℝ ℝ).flip
  have hi : LocallyIntegrable f volume := hf.locallyIntegrable
  have h1 : ContDiff ℝ 1 g := hg.of_le (by decide)
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  have d : fderiv ℝ (smoothAverage f g) = f ⋆[L.precompR ℂ,volume] fderiv ℝ g :=
    funext fun z => (hc.hasFDerivAt_convolution_right L hi h1 z).fderiv
  have dd := ((hc.fderiv ℝ).hasFDerivAt_convolution_right (L.precompR ℂ) hi h2 x).fderiv
  have cc := (hc.fderiv ℝ).fderiv ℝ
  have ct := h2.continuous_fderiv one_ne_zero
  let g1 (z : ℂ) := fderiv ℝ (fderiv ℝ g) z v
  have cc1 : HasCompactSupport g1 :=
    cc.comp_left (g := fun m : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => m v) rfl
  have ct1 : Continuous g1 := ct.clm_apply continuous_const
  have cc2 : HasCompactSupport (fun z => g1 z v) :=
    cc1.comp_left (g := fun m : ℂ →L[ℝ] ℝ => m v) rfl
  have ct2 : Continuous (fun z => g1 z v) := ct1.clm_apply continuous_const
  have e : (fun y => f y * fderiv ℝ (fderiv ℝ g) (x-y) v v) =
      fun y => L (f y) (g1 (x-y) v) := by funext y; exact mul_comm _ _
  rw [e]
  refine ⟨?_,cc2.convolutionExists_right L hi ct2 x⟩
  rw [d,dd,convolution_precompR_apply _ hi cc ct,
      convolution_precompR_apply _ hi cc1 ct1]
  rfl

lemma reflect_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : Differentiable ℝ g) (a x : ℂ) :
    fderiv ℝ (fun z => g (a-z)) x = - fderiv ℝ g (a-x) := by
  have de := ((hg (a-x)).hasFDerivAt.comp x
    ((hasFDerivAt_const a x (𝕜 := ℝ)).sub (hasFDerivAt_id x))).fderiv
  simpa using! de

lemma reflected_laplacian {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (x y : ℂ) :
    Δ (fun z => g (x-z)) y = Δ g (x-y) := by
  have d := funext (reflect_derivative (hg.differentiable (by decide)) x)
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,d,
    fderiv_fun_neg,reflect_derivative (h2.differentiable one_ne_zero), neg_neg]

theorem laplacian_smoothAverage {f g : ℂ → ℝ} (hf : Continuous f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (x : ℂ) :
    Δ (smoothAverage f g) x = ∫ y, f y * Δ (fun z => g (x-z)) y := by
  have a := second_integral hf hg hc x 1
  have b := second_integral hf hg hc x Complex.I
  simp only [reflected_laplacian hg,laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,mul_add,a.1,b.1,integral_add a.2 b.2]

end DMM
