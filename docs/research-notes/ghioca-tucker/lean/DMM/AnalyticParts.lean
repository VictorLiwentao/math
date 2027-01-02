import DMM.AnalyticCurl
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration by parts against a genuinely compactly supported test.
The coefficients need only be smooth near the support of that test. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
variable {f g : Test}

lemma local_product (hf : ∀ x ∈ tsupport g, ContinuousAt f x) (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable (fun x => f x * g x) volume := by
  apply Continuous.integrable_of_hasCompactSupport _ (hs.mul_left (f := f))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ tsupport g
  · exact (hf x h).mul hg.continuousAt
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  change f y * g y = 0
  rw [hy,Pi.zero_apply,mul_zero]

lemma right_int (hf : ∀ x ∈ tsupport g, ContinuousAt f x) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : Patch) :
    Integrable (fun x => f x * fderiv ℝ g x v) volume :=
  local_product (fun x hx => hf x (tsupport_fderiv_apply_subset ℝ v hx))
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hs.fderiv_apply ℝ v)

lemma left_int (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 f x) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : Patch) :
    Integrable (fun x => fderiv ℝ f x v * g x) volume :=
  local_product (fun x hx => ((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const) hg.continuous hs

lemma dz_parts (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 f x) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : Patch) :
    (∫ x, f x * dz v g x) = - ∫ x, dz v f x * g x := by
  letI : (volume : Measure Patch).IsAddHaarMeasure := by
    change ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure
    infer_instance
  have hi := left_int hf hg hs
  have hj := right_int (fun x h => (hf x h).continuousAt) hg hs
  have h (a : Patch) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi a) (hj a) (local_product (fun x hx => (hf x hx).continuousAt) hg.continuous hs)
    (fun x hx => (hf x hx).differentiableAt one_ne_zero)
    (fun x _ => hg.differentiable one_ne_zero x)
  simp only [dz,mul_sub,sub_mul,mul_assoc,mul_left_comm (f _) I]
  rw [integral_sub (hj _) ((hj _).const_mul I),integral_sub (hi _) ((hi _).const_mul I),
    integral_const_mul,integral_const_mul,h,h]
  ring

end DMM.BT
