module

public import SolvedProblems.SibsonComparison
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The order-infinity endpoint via the essential supremum under the input
law. Markov's inequality and a geometric limit give the power-norm limit. -/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def exponent (n : ℕ) : ℝ := ↑(n+2 : ℕ)

theorem exponent_gt (n : ℕ) : 1 < exponent n := by unfold exponent; push_cast; linarith

theorem essSup_eq (f : X → ℝ) (hf : Measurable f) :
    eLpNormEssSup f μ = ⨆ n : ℕ, eLpNorm' f (exponent n) μ := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨u,hu,hs,hu'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨v,hv,huv,hv'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hu'
    have hv₀ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le huv)
    have huv' := (ENNReal.ofReal_lt_ofReal_iff hv₀).mp huv
    let s := {x | ENNReal.ofReal v ≤ ‖f x‖ₑ}
    have hm (n : ℕ) : (μ s).toReal ≤ (u/v)^(n+2) := by
      have hp := zero_lt_one.trans (exponent_gt n)
      have h1 : eLpNorm' f (exponent n) μ ≤ ENNReal.ofReal u :=
        (le_iSup (fun k => eLpNorm' f (exponent k) μ) n).trans hs.le
      have h2 := ENNReal.rpow_le_rpow h1 hp.le
      rw [eLpNorm',one_div,ENNReal.rpow_inv_rpow hp.ne'] at h2
      have h3 := (mul_meas_ge_le_lintegral (μ := μ)
        (hf.enorm.pow_const (exponent n)) ((ENNReal.ofReal v)^(exponent n))).trans h2
      have h4 : (ENNReal.ofReal v)^(exponent n) * μ s ≤ (ENNReal.ofReal u)^(exponent n) := by
        apply le_trans _ h3
        exact mul_le_mul_right (measure_mono (fun _ hx => ENNReal.rpow_le_rpow hx hp.le)) _
      simp only [exponent,ENNReal.rpow_natCast] at h4
      have h5 := ENNReal.toReal_mono (by finiteness) h4
      rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal hv] at h5
      rwa [div_pow,le_div_iff₀ (by positivity),mul_comm]
    have hz : (μ s).toReal ≤ 0 := by
      apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu hv)
        ((div_lt_one hv₀).mpr huv'))
      filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      simpa [Nat.sub_add_cancel hn] using hm (n-2)
    have hnull : μ s = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm hz ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)
    apply hv'.not_ge
    refine essSup_le_of_ae_le _ ?_
    exact (show ∀ᵐ x ∂μ, x ∉ s from by simpa [ae_iff] using hnull).mono
      (fun _ hx => (lt_of_not_ge hx).le)
  · exact iSup_le fun n => eLpNorm'_le_eLpNormEssSup (zero_lt_one.trans (exponent_gt n))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {g : ℝ → ℝ} {U V : X → E}

def infinity (μ : Measure X) (U : X → E) (g : ℝ → ℝ) : EReal :=
  ENNReal.log (∫⁻ z, essSup (fun x => ENNReal.ofReal (g ‖z - U x‖)) μ)

theorem infinity_eq (hU : Measurable U) (hg : IsRadialProfile g E) :
    infinity μ U g = ENNReal.log (⨆ n, radius μ U g (exponent n)) := by
  let w := fun z x => g ‖z-U x‖
  have hw (z : E) : Measurable (w z) := (radial_meas hg).comp (measurable_const.sub hU)
  have hw' (z x) : ‖w z x‖ₑ = ENNReal.ofReal (g ‖z - U x‖) := by
    simp [w,← ofReal_norm,
      Real.norm_eq_abs,abs_of_nonneg (hg.1 _ (norm_nonneg _))]
  have ht (z : E) (a : ℝ) : eLpNorm' (w z) a μ = moment μ U g a z ^ a⁻¹ := by
    simp only [eLpNorm',hw',one_div,moment]
  have he (z : E) : essSup (fun x => ENNReal.ofReal (g ‖z-U x‖)) μ =
      ⨆ n, moment μ U g (exponent n) z ^ (exponent n)⁻¹ := by
    simpa only [eLpNormEssSup,hw',ht] using essSup_eq μ (w z) (hw z)
  unfold infinity
  simp_rw [he]
  congr 1
  apply lintegral_iSup
  · intro n
    have h : Measurable (fun p : E × X => ENNReal.ofReal (g ‖p.1-U p.2‖) ^ exponent n) :=
      ((radial_meas hg).comp (measurable_fst.sub (hU.comp measurable_snd))).ennreal_ofReal.pow_const _
    exact h.lintegral_prod_right'.pow_const _
  · intro i j hij z
    dsimp only
    rw [← ht,← ht]
    exact eLpNorm'_le_eLpNorm'_of_exponent_le (zero_lt_one.trans (exponent_gt i))
      (by unfold exponent; exact_mod_cast Nat.add_le_add_right hij 2) μ
      (hw z).aestronglyMeasurable

theorem infinity_le [Nontrivial E] (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) :
    infinity μ V g ≤ infinity μ U g := by
  rw [infinity_eq μ hU hg,infinity_eq μ hV hg]
  exact ENNReal.log_le_log (iSup_mono fun n => radius_gt_one μ hU hV h hg (exponent_gt n))

end RadialMixture.Sibson
