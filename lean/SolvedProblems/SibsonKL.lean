module

public import SolvedProblems.Sibson
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Identification of the order-one formula with mathlib's relative entropy. -/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter InformationTheory
open scoped ENNReal

theorem divergence_meas {A : Type*} [MeasurableSpace A] {w m : A → ℝ}
    (hw : Measurable w) (hm : Measurable m) :
    Measurable (fun p => divergence (w p) (m p)) := by
  unfold divergence
  refine Measurable.ite (measurableSet_eq_fun hm measurable_const) ?_ ?_
  · exact Measurable.ite (measurableSet_eq_fun hw measurable_const) measurable_const measurable_const
  · fun_prop

theorem kl_density {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {w m : A → ℝ} (hw : Measurable w) (hm : Measurable m)
    (hi : Integrable w ν) (hi' : Integrable m ν)
    (hn : ∀ p, 0 ≤ w p) (hn' : ∀ p, 0 ≤ m p)
    (hs : ∀ᵐ p ∂ν, m p = 0 → w p = 0) :
    klDiv (ν.withDensity fun p => ENNReal.ofReal (w p))
      (ν.withDensity fun p => ENNReal.ofReal (m p)) =
      ∫⁻ p, divergence (w p) (m p) ∂ν := by
  let P := ν.withDensity fun p => ENNReal.ofReal (m p)
  let d := fun p => ENNReal.ofReal (w p / m p)
  have hd : Measurable d := (hw.div hm).ennreal_ofReal
  have he : (ν.withDensity fun p => ENNReal.ofReal (w p)) = P.withDensity d := by
    unfold P
    rw [← withDensity_mul ν hm.ennreal_ofReal hd]
    apply withDensity_congr_ae
    filter_upwards [hs] with p hp
    rw [Pi.mul_apply]
    unfold d
    rw [← ENNReal.ofReal_mul (hn' p)]
    by_cases h : m p = 0
    · simp [h,hp h]
    · rw [mul_div_cancel₀ _ h]
  let : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hi'.hasFiniteIntegral
  let : IsFiniteMeasure (P.withDensity d) := he ▸
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  rw [he,klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous P d)]
  have hr := Measure.rnDeriv_withDensity P hd
  have h1 : (∫⁻ p, ENNReal.ofReal (klFun (((P.withDensity d).rnDeriv P) p).toReal) ∂P) =
      ∫⁻ p, ENNReal.ofReal (klFun (d p).toReal) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hr] with p hp
    rw [hp]
  rw [h1]
  unfold P
  rw [lintegral_withDensity_eq_lintegral_mul ν (g := fun p => ENNReal.ofReal (klFun (d p).toReal)) hm.ennreal_ofReal
    (continuous_klFun.measurable.comp hd.ennreal_toReal).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hs] with p hp
  rw [Pi.mul_apply]
  by_cases h : m p = 0
  · simp [h,hp h,divergence]
  unfold d
  rw [divergence,ite_eq_right h,ENNReal.toReal_ofReal (div_nonneg (hn p) (hn' p)),
    ← ENNReal.ofReal_mul (hn' p),klFun]
  congr 1
  rw [mul_sub,mul_add,← mul_assoc,mul_div_cancel₀ _ h]
  ring

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure X) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {U V : X → E}

def joint (μ : Measure X) (U : X → E) (g : ℝ → ℝ) : Measure (E × X) :=
  ((volume : Measure E).prod μ).withDensity fun p => ENNReal.ofReal (g ‖p.1-U p.2‖)

def output (μ : Measure X) (U : X → E) (g : ℝ → ℝ) : Measure E :=
  volume.withDensity fun z => ENNReal.ofReal (mixture μ U g z)

theorem mutual_kl (hU : Measurable U) (hg : IsRadialProfile g E) :
    mutualInfo μ U g = klDiv (joint μ U g) ((output μ U g).prod μ) := by
  let w := fun p : E × X => g ‖p.1-U p.2‖
  let m := fun p : E × X => mixture μ U g p.1
  have hw : Measurable w := (radial_meas hg).comp (measurable_fst.sub (hU.comp measurable_snd))
  have hm : Measurable m := (mixture_meas μ hU hg).comp measurable_fst
  have hs : ∀ᵐ p ∂(volume : Measure E).prod μ, m p = 0 → w p = 0 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun hm measurable_const).imp
      (measurableSet_eq_fun hw measurable_const))).mpr
    filter_upwards [(joint_int μ hU hg).prod_left_ae] with z hz
    by_cases h : mixture μ U g z = 0
    · have hh := (integral_eq_zero_iff_of_nonneg (fun _ => hg.1 _ (norm_nonneg _)) hz).mp h
      filter_upwards [hh] with x hx _
      exact hx
    · exact ae_of_all _ fun _ e => (h e).elim
  unfold joint output
  rw [prod_withDensity_left (mixture_meas μ hU hg).ennreal_ofReal,
    kl_density hw hm (joint_int μ hU hg).swap ((mixture_int μ hU hg).comp_fst μ)
      (fun _ => hg.1 _ (norm_nonneg _)) (fun p => mixture_nn μ U hg p.1) hs,
    lintegral_prod _ (divergence_meas hw hm).aemeasurable]
  rfl

end RadialMixture.Sibson
