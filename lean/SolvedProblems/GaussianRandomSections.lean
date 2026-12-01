module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude.Dvoretzky
open MeasureTheory ProbabilityTheory Real Set Filter Complex
open scoped Topology RealInnerProductSpace BigOperators
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

def gaussianSum (v : EuclideanSpace ℝ ι) (g : ι → E) := ∑ i, v i • g i

theorem gaussianSum_measurable (v : EuclideanSpace ℝ ι) :
    Measurable (gaussianSum (E:=E) v) := by unfold gaussianSum;fun_prop

theorem gaussianSum_law (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1) :
    MeasurePreserving (gaussianSum v) (Measure.pi (fun _ : ι => stdGaussian E)) (stdGaussian E) := by
  classical
  refine ⟨gaussianSum_measurable v, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_apply, integral_map (gaussianSum_measurable v).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [gaussianSum,sum_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f:=fun i (x : E) =>
    Complex.exp ((⟪v i • x,t⟫ : ℂ)*Complex.I))]
  have hi (i : ι) : (∫ x : E,Complex.exp ((⟪v i • x,t⟫ : ℂ)*Complex.I) ∂stdGaussian E) =
      Complex.exp (- (‖v i • t‖ : ℂ)^2 / 2) := by
    simpa [charFun_apply,real_inner_smul_left,real_inner_smul_right] using charFun_stdGaussian (v i • t)
  simp_rw [hi,← Complex.exp_sum,charFun_stdGaussian, norm_smul,Real.norm_eq_abs,Complex.ofReal_mul,
    mul_pow,← Complex.ofReal_pow,sq_abs,neg_div,Finset.sum_neg_distrib,← Finset.sum_div,← Finset.sum_mul,
    ← Complex.ofReal_sum,← EuclideanSpace.real_norm_sq_eq,hv]
  simp

def gaussianLinear (A : E →L[ℝ] X) (g : ι → E) : EuclideanSpace ℝ ι →L[ℝ] X :=
  ∑ i, (PiLp.proj 2 (fun _ : ι => ℝ) i).smulRight (A (g i))

theorem gaussianLinear_apply (A : E →L[ℝ] X) (g : ι → E) (v : EuclideanSpace ℝ ι) :
    gaussianLinear A g v = A (gaussianSum v g) := by simp [gaussianLinear,gaussianSum]

end BanachMagnitude.Dvoretzky
