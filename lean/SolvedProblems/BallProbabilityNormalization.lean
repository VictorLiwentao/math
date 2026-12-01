module
public import SolvedProblems.BallAllRays
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
open scoped Topology ENNReal
def normalized {k : ℕ} (f : Coordinates k→ℝ) (x : Coordinates k) := (∫ y,f y)⁻¹*f x
def lawOf {k : ℕ} (f : Coordinates k→ℝ) : Measure (Coordinates k) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem normalized_probability {k : ℕ} {f : Coordinates k→ℝ} (intg : Integrable f)
    (positive : 0<∫ y,f y) (nn : ∀ x,0≤f x) : IsProbabilityMeasure (lawOf (normalized f)) := by
  constructor
  unfold normalized
  rw [lawOf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
    (intg.const_mul (∫ y,f y)⁻¹) (.of_forall (fun x => mul_nonneg (inv_nonneg.mpr positive.le) (nn x)))]
  simp [integral_const_mul,positive.ne']
theorem normalized_rays {k : ℕ} {f : Coordinates k→ℝ} (h : finitePositiveRays f) (positive : 0<∫ y,f y) :
    finitePositiveRays (normalized f) := by
  intro q qp v hv
  have eq (r : ℝ) : rayIntegrand q (normalized f) v r=(∫ y,f y)⁻¹*rayIntegrand q f v r := by unfold normalized rayIntegrand;ring
  have funEq : rayIntegrand q (normalized f) v=fun r => (∫y,f y)⁻¹*rayIntegrand q f v r := funext eq
  rw [funEq,integral_const_mul]
  exact ⟨(h q qp v hv).1.const_mul _,mul_pos (inv_pos.mpr positive) (h q qp v hv).2⟩
theorem normalized_power {k : ℕ} {β : ℝ} {f : Coordinates k→ℝ} {A : Set (Coordinates k)}
    (positive : 0<∫ y,f y) (nn : ∀ x,0≤f x) (c : ConvexOn ℝ A (fun x => (f x)^(-(1/β)))) :
    ConvexOn ℝ A (fun x => (normalized f x)^(-(1/β))) := by
  apply (ConvexOn.smul (Real.rpow_nonneg (inv_nonneg.mpr positive.le) (-(1/β))) c).congr
  intro x hx
  simp [normalized,Real.mul_rpow (inv_nonneg.mpr positive.le) (nn x)]
theorem normalized_gauge {k : ℕ} {f : Coordinates k→ℝ} {p : ℝ} (positive : 0<∫ y,f y) (pp : 0<p)
    (nn : ∀ x,0≤f x) (v : Coordinates k) :
    gauge p (normalized f) v=((∫ y,f y)⁻¹)^(-(1/p))*gauge p f v := by
  have eq (r : ℝ) : rayIntegrand p (normalized f) v r=(∫ y,f y)⁻¹*rayIntegrand p f v r := by unfold normalized rayIntegrand;ring
  have pos : 0≤p*∫ r in Ioi 0,rayIntegrand p f v r := mul_nonneg pp.le (setIntegral_nonneg measurableSet_Ioi (fun r hr => mul_nonneg (Real.rpow_nonneg hr.le _) (nn _)))
  simp only [gauge,eq,integral_const_mul,mul_left_comm p (∫ y,f y)⁻¹,Real.mul_rpow (inv_nonneg.mpr positive.le) pos]
theorem normalized_violation {k : ℕ} {f : Coordinates k→ℝ} {p : ℝ} (positive : 0<∫ y,f y) (pp : 0<p)
    (nn : ∀ x,0≤f x) {u v : Coordinates k} (h : gauge p f u+gauge p f v<gauge p f (u+v)) :
    gauge p (normalized f) u+gauge p (normalized f) v<gauge p (normalized f) (u+v) := by
  simp only [normalized_gauge positive pp nn,←mul_add]
  exact mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos (inv_pos.mpr positive) _)
theorem normalized_support {k : ℕ} {f : Coordinates k→ℝ} (h : 0<∫ y,f y) :
    Function.support (normalized f)=Function.support f := by
  ext x;simp [normalized,Function.mem_support,h.ne']
theorem law_even {k : ℕ} (f : Coordinates k→ℝ) (hf : Measurable f) (even : ∀ x,f (-x)=f x) :
    (lawOf f).map Neg.neg=lawOf f := by
  letI : (volume : Measure (Coordinates k)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  ext s hs
  rw [Measure.map_apply measurable_neg hs,lawOf,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  have h := (Measure.measurePreserving_neg (volume : Measure (Coordinates k))).restrict_preimage hs
  have hi := h.lintegral_comp_emb (Homeomorph.neg (Coordinates k)).measurableEmbedding (fun x => ENNReal.ofReal (f x))
  simpa [Function.comp_def,even] using hi
end SharpBallBody
