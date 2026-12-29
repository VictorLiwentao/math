module

public import SolvedProblems.SibsonGap
public import SolvedProblems.SibsonSignal

/-! The order-one comparison, using a nonnegative integration formula
rather than a difference of differential entropies. -/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure X) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {U V : X → E}

/-- Relative entropy of the joint density against the product density,
both with respect to output volume times the input law. -/
def mutualInfo (μ : Measure X) (U : X → E) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ x, divergence (g ‖z-U x‖) (mixture μ U g z) ∂μ

def surplus (μ : Measure X) (U : X → E) (g : ℝ → ℝ) (b : ℝ) (z : E) :=
  mixture μ U (fun r => hinge b (g r)) z - hinge b (mixture μ U g z)

theorem joint_int (hU : Measurable U) (hg : IsRadialProfile g E) :
    Integrable (fun p : X × E => g ‖p.2 - U p.1‖) (μ.prod volume) := by
  have h : Measurable (fun p : X × E => g ‖p.2 - U p.1‖) :=
    (radial_meas hg).comp (measurable_snd.sub (hU.comp measurable_fst))
  apply (integrable_prod_iff h.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun x => profile_shift_int hg (U x)),?_⟩
  have hc (x : X) : (∫ z : E, ‖g ‖z - U x‖‖) = ∫ z : E, ‖g ‖z‖‖ :=
    by simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) (fun z : E => ‖g ‖z‖‖) (-U x)
  simp_rw [hc]
  exact integrable_const _

omit [Nontrivial E] in
theorem hinge_profile (hg : IsRadialProfile g E) {b : ℝ} (hb : 0 ≤ b) :
    IsRadialProfile (fun r => hinge b (g r)) E := by
  refine ⟨fun _ _ => le_max_right _ _, fun _ hs _ ht h =>
    max_le_max (sub_le_sub (hg.2.1 hs ht h) le_rfl) le_rfl,?_⟩
  exact hinge_integrable hg.2.2 (fun z => hg.1 _ (norm_nonneg _)) hb

omit [Nontrivial E] in
theorem surplus_meas (hU : Measurable U) (hg : IsRadialProfile g E) :
    Measurable (fun p : E × ℝ => surplus μ U g p.2 p.1) := by
  have h : Measurable (fun p : (E × ℝ) × X => g ‖p.1.1 - U p.2‖) :=
    (radial_meas hg).comp ((measurable_fst.comp measurable_fst).sub (hU.comp measurable_snd))
  have hh : Measurable (fun p : (E × ℝ) × X => hinge p.1.2 (g ‖p.1.1 - U p.2‖)) :=
    (h.sub (measurable_snd.comp measurable_fst)).max measurable_const
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sub
    (((mixture_meas μ hU hg).comp measurable_fst).sub measurable_snd |>.max measurable_const)

theorem mutual_eq (hU : Measurable U) (hg : IsRadialProfile g E) :
    mutualInfo μ U g = ∫⁻ b in Ioi (0:ℝ), ENNReal.ofReal b⁻¹ *
      ∫⁻ z, ENNReal.ofReal (surplus μ U g b z) := by
  have he : mutualInfo μ U g =
      ∫⁻ z, ∫⁻ b in Ioi (0:ℝ), ENNReal.ofReal b⁻¹ * ENNReal.ofReal (surplus μ U g b z) := by
    apply lintegral_congr_ae
    filter_upwards [(joint_int μ hU hg).prod_left_ae] with z hz
    exact mean_gap ((radial_meas hg).comp (measurable_const.sub hU)) hz
      (fun _ => hg.1 _ (norm_nonneg _))
  rw [he,lintegral_lintegral_swap]
  · apply lintegral_congr
    intro b
    exact lintegral_const_mul _ (((surplus_meas μ hU hg).comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal)
  · exact (measurable_snd.inv.ennreal_ofReal.mul
      (surplus_meas μ hU hg).ennreal_ofReal).aemeasurable

theorem surplus_integral (hU : Measurable U) (hg : IsRadialProfile g E) {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ z, ENNReal.ofReal (surplus μ U g b z)) =
      ENNReal.ofReal ((∫ z, mixture μ U (fun r => hinge b (g r)) z) -
        ∫ z, hinge b (mixture μ U g z)) := by
  have hi := mixture_int μ hU (hinge_profile hg hb)
  have hi' := hinge_integrable (mixture_int μ hU hg) (mixture_nn μ U hg) hb
  have hn : 0 ≤ᵐ[volume] surplus μ U g b := by
    filter_upwards [(joint_int μ hU hg).prod_left_ae] with z hz
    have he := (gap_integral hz (fun _ => hg.1 _ (norm_nonneg _)) hb).2
    exact le_trans (integral_nonneg (fun _ => gap_nn _ _ _)) he.le
  rw [← integral_sub hi hi']
  exact (ofReal_integral_eq_lintegral_ofReal (hi.sub hi') hn).symm

theorem mutual_le (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) :
    mutualInfo μ V g ≤ mutualInfo μ U g := by
  rw [mutual_eq μ hU hg,mutual_eq μ hV hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  have hb' : 0 ≤ b := le_of_lt hb
  rw [surplus_integral μ hU hg hb',surplus_integral μ hV hg hb']
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (sub_le_sub (h _ (hinge_profile hg hb')).1.ge ((h _ hg).2 b hb'))) zero_le

end RadialMixture.Sibson
