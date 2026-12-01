module

public import SolvedProblems.ProcessInformationLatent
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CentralLimitTheorem

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal MeasureTheory

/-- Cancellation against a Gaussian identifies the compactly supported component,
which cannot itself be a Gaussian of strictly positive variance. -/
theorem bounded_gaussian_convolution {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r v : ℝ≥0} (rpos : 0<r) (M : ℝ) (bound : ν (Ioi M)=0) :
    ν ∗ gaussianReal 0 v ≠ gaussianReal 0 (r+v) := by
  intro eq
  have both : ν ∗ gaussianReal 0 v = gaussianReal 0 r ∗ gaussianReal 0 v := by
    simpa [gaussianReal_conv_gaussianReal] using eq
  have id : ν=gaussianReal 0 r := by
    apply Measure.ext_of_charFun
    funext t
    have h := congrArg (fun μ : Measure ℝ => charFun μ t) both
    simp only [charFun_conv] at h
    apply mul_right_cancel₀ _ h
    rw [charFun_gaussianReal];exact Complex.exp_ne_zero _
  rw [id] at bound
  have h := gaussianReal_absolutelyContinuous' (0:ℝ) rpos.ne' bound
  simpa using h

def boundedPart (x : ℝ) := (sqrt 2/16)*(x-∫z,z ∂latent)
def boundedLaw := latent.map boundedPart
instance : IsProbabilityMeasure boundedLaw := (Measure.isProbabilityMeasure_map_iff (μ:=latent) (f:=boundedPart) (by unfold boundedPart;fun_prop)).mpr inferInstance

def signalVariance : ℝ≥0 := ⟨latentVariance/128,by positivity [latentVariance_pos]⟩
def gaussianVariance : ℝ≥0 := 1-signalVariance
def limitLaw : ProbabilityMeasure ℝ := ⟨boundedLaw ∗ gaussianReal 0 gaussianVariance,inferInstance⟩

theorem boundedPart_meas : Measurable boundedPart := by unfold boundedPart;fun_prop
theorem boundedLaw_bounded : boundedLaw (Ioi ((sqrt 2/16)*(1-∫z,z ∂latent)))=0 := by
  rw [boundedLaw,Measure.map_apply boundedPart_meas measurableSet_Ioi]
  apply compl_mem_ae_iff.mp
  exact latent_support.mono fun z hz => not_lt_of_ge (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hz.2 _) (by positivity : 0≤sqrt 2/16))

theorem signalVariance_pos : 0<signalVariance := by change 0<latentVariance/128;positivity [latentVariance_pos]
theorem variances_add : signalVariance + gaussianVariance = 1 := by
  apply add_tsub_cancel_of_le
  change latentVariance/128≤1; linarith [latentVariance_le]

theorem limit_nonGaussian : (limitLaw : Measure ℝ)≠gaussianReal 0 1 := by
  rw [←variances_add]
  exact bounded_gaussian_convolution signalVariance_pos _ boundedLaw_bounded

end ProcessInformation
