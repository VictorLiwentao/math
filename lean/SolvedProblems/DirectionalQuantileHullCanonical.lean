module

public import SolvedProblems.DirectionalQuantileHullCriterion
public import Mathlib.Probability.CDF

@[expose] public section
noncomputable section
namespace DirectionalQuantileHull
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace Pointwise

private lemma projected_no_atoms {d : ℕ} (μ : Measure (Space d)) (ac : μ ≪ volume)
    (u : Direction d) (t : ℝ) : μ {x : Space d | ⟪u.val,x⟫ = t} = 0 := by
  let L := (innerSL ℝ u.val).toLinearMap
  have hp : L.ker ≠ ⊤ := by
    intro e
    have hh : u.val ∈ L.ker := e ▸ Submodule.mem_top
    have hz : ⟪u.val,u.val⟫ = 0 := hh
    rw [real_inner_self_eq_norm_sq,u.property] at hz
    norm_num at hz
  let y := -(t • u.val)
  have eq : {x : Space d | ⟪u.val,x⟫ = t} = (fun x => x+y) ⁻¹' (L.ker : Set (Space d)) := by
    ext x
    change ⟪u.val,x⟫ = t ↔ ⟪u.val,x+ -(t • u.val)⟫ = 0
    rw [inner_add_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u.property]
    ring_nf
    constructor <;> intro h <;> linarith
  apply ac
  rw [eq,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume L.ker hp

private lemma exists_quantile {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ac : μ ≪ volume) (u : Direction d) (p : ℝ) (hp : 0<p) (hp' : p<1) :
    ∃ t, μ.real (cut u t) = 1-p := by
  let L := innerSL ℝ u.val
  let ν := μ.map L
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).mpr inferInstance
  have null (t : ℝ) : ν {t} = 0 := by
    rw [show ν = μ.map L from rfl,Measure.map_apply L.continuous.measurable (measurableSet_singleton _)]
    exact projected_no_atoms μ ac u t
  have continuous : Continuous (cdf ν) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    rw [(cdf ν).rightLim_eq]
    have ht := (cdf ν).measure_singleton t
    rw [measure_cdf,null] at ht
    have h := ENNReal.ofReal_eq_zero.mp ht.symm
    exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (by linarith)
  obtain ⟨l,hl⟩ := ((tendsto_cdf_atBot ν).eventually_lt tendsto_const_nhds
    (show 0 < 1-p by linarith)).exists
  obtain ⟨r,hr⟩ := (tendsto_const_nhds.eventually_lt (tendsto_cdf_atTop ν)
    (show 1-p < 1 by linarith)).exists
  obtain ⟨t,ht⟩ := intermediate_value_univ l r continuous (show 1-p ∈ Icc (cdf ν l) (cdf ν r) from ⟨hl.le,hr.le⟩)
  refine ⟨t,?_⟩
  rw [cdf_eq_real] at ht
  change ((μ.map L) (Iic t)).toReal = _ at ht
  rw [Measure.map_apply L.continuous.measurable measurableSet_Iic] at ht
  exact ht

/-- An upper p-tail directional quantile. Only inputs between zero and one
enter either asymptotic condition for sufficiently large sample sizes. -/
def upperQuantile {d : ℕ} (μ : Measure (Space d)) (u : Direction d) (p : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, μ.real (cut u t) = 1-p then h.choose else 0

theorem upperQuantile_spec {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ac : μ ≪ volume) (u : Direction d) (p : ℝ) (hp : 0<p) (hp' : p<1) :
    μ.real (cut u (upperQuantile μ u p)) = 1-p := by
  have h := exists_quantile μ ac u p hp hp'
  simpa only [upperQuantile,dite_eq_left h] using h.choose_spec

/-- The manuscript's equivalence for the actual directional quantiles of any
centrally symmetric probability law with continuous positive Lebesgue density. -/
theorem positive_density_criterion {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (f : Space d → ℝ) (continuous : Continuous f) (pos : ∀ x, 0 < f x)
    (density : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    (∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody (upperQuantile μ) n) δ n)) atTop (𝓝 1)) ↔
    (∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |upperQuantile μ u (a/n) / upperQuantile μ u (b/n) - 1| < ε) := by
  have ac : μ ≪ volume := density ▸ withDensity_absolutelyContinuous _ _
  have reverse : volume ≪ μ := by
    rw [density]
    exact withDensity_absolutelyContinuous' (ENNReal.continuous_ofReal.comp continuous).aemeasurable
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (pos x)).ne')
  let _ : μ.IsOpenPosMeasure := reverse.isOpenPosMeasure
  exact quantile_hull_iff μ ac (upperQuantile μ) (upperQuantile_spec μ ac)

end DirectionalQuantileHull
