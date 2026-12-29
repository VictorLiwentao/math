module

public import SolvedProblems.SibsonSignal

/-! Sibson information at every finite positive order other than one.
Truncation is on the powered density. Monotone convergence first in the
prior and then in the observation variable handles arbitrary power tails. -/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure X) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {U V : X → E} {a : ℝ}

def moment (μ : Measure X) (U : X → E) (g : ℝ → ℝ) (a : ℝ) (z : E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (g ‖z-U x‖) ^ a ∂μ

def radius (μ : Measure X) (U : X → E) (g : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, moment μ U g a z ^ a⁻¹

def information (μ : Measure X) (U : X → E) (g : ℝ → ℝ) (a : ℝ) : EReal :=
  ((a/(a-1) : ℝ) : EReal) * ENNReal.log (radius μ U g a)

theorem trunc_mono (hg : IsRadialProfile g E) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    Monotone (fun n => trunc g a n r) := by
  intro n m h
  dsimp only
  have h' : (n:ℝ) ≤ m := by exact_mod_cast h
  by_cases hn : r ≤ n
  · simp only [trunc,ite_eq_left hn,ite_eq_left (hn.trans h')]
    exact min_le_min le_rfl h'
  · rw [trunc,ite_eq_right hn]
    exact (trunc_bounds hg a m hr).1

theorem trunc_sup (hg : IsRadialProfile g E) {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    (⨆ n : ℕ, ENNReal.ofReal (trunc g a n r)) = ENNReal.ofReal (g r) ^ a := by
  rw [ENNReal.ofReal_rpow_of_nonneg (hg.1 _ hr) ha.le]
  apply le_antisymm
  · apply iSup_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    unfold trunc
    split
    · exact min_le_left _ _
    · exact Real.rpow_nonneg (hg.1 _ hr) _
  · obtain ⟨n,hn⟩ := exists_nat_gt (max r (g r^a))
    apply le_iSup_of_le n
    rw [trunc,ite_eq_left ((le_max_left _ _).trans hn.le),
        min_eq_left ((le_max_right _ _).trans hn.le)]

theorem trunc_mixture (hU : Measurable U) (hg : IsRadialProfile g E)
    (ha : 0 < a) (n : ℕ) (z : E) :
    ENNReal.ofReal (mixture μ U (trunc g a n) z) =
      ∫⁻ x, ENNReal.ofReal (trunc g a n ‖z-U x‖) ∂μ := by
  apply ofReal_integral_eq_lintegral_ofReal
  · apply Integrable.of_bound ((radial_meas (trunc_profile hg ha n)).comp
      (measurable_const.sub hU)).aestronglyMeasurable (n:ℝ)
    exact ae_of_all _ fun x => by
      obtain ⟨hl,hu⟩ := trunc_bounds hg a n (norm_nonneg (z-U x))
      change ‖trunc g a n ‖z - U x‖‖ ≤ n
      rwa [Real.norm_eq_abs,abs_of_nonneg hl]
  exact ae_of_all _ fun x => (trunc_bounds hg a n (norm_nonneg (z-U x))).1

theorem trunc_mixture_mono (hU : Measurable U) (hg : IsRadialProfile g E)
    (ha : 0 < a) (z : E) :
    Monotone (fun n => ENNReal.ofReal (mixture μ U (trunc g a n) z)) := by
  intro n m h
  dsimp only
  rw [trunc_mixture μ hU hg ha,trunc_mixture μ hU hg ha]
  exact lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (trunc_mono hg (norm_nonneg (z-U x)) a h)

theorem moment_sup (hU : Measurable U) (hg : IsRadialProfile g E)
    (ha : 0 < a) (z : E) :
    moment μ U g a z = ⨆ n, ENNReal.ofReal (mixture μ U (trunc g a n) z) := by
  simp_rw [moment,← trunc_sup hg (norm_nonneg _) ha,trunc_mixture μ hU hg ha]
  apply lintegral_iSup
  · intro n
    exact ((radial_meas (trunc_profile hg ha n)).comp
      (measurable_const.sub hU)).ennreal_ofReal
  · intro i j h x
    exact ENNReal.ofReal_le_ofReal (trunc_mono hg (norm_nonneg (z-U x)) a h)

theorem radius_sup (hU : Measurable U) (hg : IsRadialProfile g E) (ha : 0 < a) :
    radius μ U g a =
      ⨆ n, ∫⁻ z, ENNReal.ofReal (mixture μ U (trunc g a n) z) ^ a⁻¹ := by
  have hm (z : E) := trunc_mixture_mono μ hU hg ha z
  have hm' (z : E) : Monotone (fun n =>
      ENNReal.ofReal (mixture μ U (trunc g a n) z) ^ a⁻¹) :=
    fun _ _ h => ENNReal.rpow_le_rpow (hm z h) (by positivity)
  have he (z : E) : moment μ U g a z ^ a⁻¹ =
      ⨆ n, ENNReal.ofReal (mixture μ U (trunc g a n) z) ^ a⁻¹ := by
    rw [moment_sup μ hU hg ha]
    exact (iSup_eq_of_tendsto (hm' z)
      ((ENNReal.continuous_rpow_const (y := a⁻¹)).continuousAt.tendsto.comp
        (tendsto_atTop_iSup (hm z)))).symm
  simp_rw [radius,he]
  exact lintegral_iSup
    (fun n => (mixture_meas μ hU (trunc_profile hg ha n)).ennreal_ofReal.pow_const _)
    (fun _ _ h z => hm' z h)

variable [Nontrivial E]

theorem radius_gt_one (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) (ha : 1 < a) :
    radius μ V g a ≤ radius μ U g a := by
  have h0 := zero_lt_one.trans ha
  rw [radius_sup μ hV hg h0,radius_sup μ hU hg h0]
  apply iSup_mono
  intro n
  have hp := trunc_profile hg h0 n
  exact major_power_lt (inv_pos.mpr h0) (inv_lt_one_of_one_lt₀ ha) (h _ hp)
    (mixture_meas μ hU hp) (mixture_meas μ hV hp) (mixture_int μ hU hp) (mixture_int μ hV hp)
    (mixture_nn μ U hp) (mixture_nn μ V hp)

theorem radius_lt_one (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) (ha : 0 < a) (ha' : a < 1) :
    radius μ U g a ≤ radius μ V g a := by
  rw [radius_sup μ hV hg ha,radius_sup μ hU hg ha]
  apply iSup_mono
  intro n
  have hp := trunc_profile hg ha n
  exact major_power_gt ((one_lt_inv₀ ha).mpr ha') (h _ hp)
    (mixture_meas μ hU hp) (mixture_meas μ hV hp) (mixture_int μ hU hp) (mixture_int μ hV hp)
    (mixture_nn μ U hp) (mixture_nn μ V hp)

theorem information_le (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) (ha : 0 < a) (ha' : a ≠ 1) :
    information μ V g a ≤ information μ U g a := by
  unfold information
  rcases lt_or_gt_of_ne ha' with hlt|hgt
  · rw [← EReal.neg_le_neg_iff,← EReal.neg_mul,← EReal.neg_mul]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log (radius_lt_one μ hU hV h hg ha hlt))
      (by rw [← EReal.coe_neg,EReal.coe_nonneg,neg_nonneg]
          exact div_nonpos_of_nonneg_of_nonpos ha.le
            (sub_nonpos.mpr hlt.le))
  · exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log (radius_gt_one μ hU hV h hg hgt))
      (EReal.coe_nonneg.mpr (div_nonneg ha.le (sub_nonneg.mpr hgt.le)))

theorem planar_information (μ : Measure ℂ) [IsProbabilityMeasure μ] {T : ℂ → ℂ}
    (hT : LipschitzWith 1 T) (hg : IsRadialProfile g ℂ) (ha : 0 < a) (ha' : a ≠ 1) :
    information μ T g a ≤ information μ id g a :=
  information_le μ measurable_id hT.continuous.measurable (planar μ hT) hg ha ha'

theorem finite_information [Fintype X] [DecidableEq X] [MeasurableSingletonClass X]
    (motion : AnalyticMotion Finset.univ (embed ∘ U) (embed ∘ V))
    (hg : IsRadialProfile g E) (ha : 0 < a) (ha' : a ≠ 1) :
    information μ V g a ≤ information μ U g a :=
  information_le μ (measurable_of_finite U) (measurable_of_finite V) (finite μ motion) hg ha ha'

end RadialMixture.Sibson
