module

public import SolvedProblems.SibsonPower

/-! The nonnegative integral representation of the relative-entropy gap.
We take the subgradient one at the kink of the hinge. This choice changes
only an endpoint of the scalar integral. -/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter
open scoped ENNReal

def gap (b m r : ℝ) := if b ≤ m then hinge r b else hinge b r

theorem gap_nn (b m r : ℝ) : 0 ≤ gap b m r := by
  unfold gap
  split <;> exact le_max_right _ _

theorem gap_eq (b m r : ℝ) : gap b m r =
    hinge b r - hinge b m - (if b ≤ m then r - m else 0) := by
  unfold gap hinge
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total b r with hr|hr
    · rw [max_eq_left (sub_nonneg.mpr hr),max_eq_right (sub_nonpos.mpr hr)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hr),max_eq_right (sub_nonpos.mpr hr)]
      ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),sub_zero,sub_zero]

theorem piece {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : a = 0 → r = 0) :
    IntegrableOn (fun t : ℝ => r * t⁻¹) (Ioc a b) volume ∧
    (∫ t in Ioc a b, r * t⁻¹) = r * Real.log (b/a) := by
  by_cases hr : r = 0
  · simp [hr]
  have hp : 0 < a := lt_of_le_of_ne ha (fun he => hr (h he.symm))
  have hz : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun he => hp.not_ge he.1
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    intervalIntegrable_inv_iff.mpr (.inr hz)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hi.const_mul _),?_⟩
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,integral_inv hz]

theorem integrate_gap {a c m r : ℝ} {F : ℝ → ℝ} (ha : 0 ≤ a)
    (hoff : ∀ t ∉ Ioc a c, gap t m r = 0)
    (hint : IntegrableOn F (Ioc a c) volume)
    (he : ∀ t ∈ Ioc a c, F t = t⁻¹ * gap t m r) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t⁻¹ * ENNReal.ofReal (gap t m r)) =
      ENNReal.ofReal (∫ t in Ioc a c, F t) := by
  let f := fun t : ℝ => ENNReal.ofReal t⁻¹ * ENNReal.ofReal (gap t m r)
  have hf : (Ioc a c).indicator f = f := by
    funext t
    by_cases ht : t ∈ Ioc a c
    · exact indicator_of_mem ht _
    · simp [ht,f,hoff t ht]
  have hs : Ioc a c ⊆ Ioi 0 := fun t ht => ha.trans_lt ht.1
  change (∫⁻ t in Ioi (0:ℝ), f t) = _
  rw [← hf,lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hs]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a c)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change 0 ≤ F t
    rw [he t ht]
    exact mul_nonneg (inv_nonneg.mpr (ha.trans ht.1.le)) (gap_nn _ _ _)
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [he t ht,ENNReal.ofReal_mul (inv_nonneg.mpr (ha.trans ht.1.le))]

theorem scalar_gap {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t⁻¹ * ENNReal.ofReal (gap t m r)) =
      ENNReal.ofReal (r * Real.log (r/m) - r + m) := by
  have hc {a c : ℝ} (h : a ≤ c) : IntegrableOn (fun _ => (1:ℝ)) (Ioc a c) volume ∧
      (∫ _ in Ioc a c, (1:ℝ)) = c-a := by
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp intervalIntegrable_const,?_⟩
    rw [← intervalIntegral.integral_of_le h,intervalIntegral.integral_const]
    simp
  rcases le_total r m with h|h
  · obtain ⟨hi,he⟩ := piece (r:=r) hr h id
    obtain ⟨hi',he'⟩ := hc h
    have h0 (t : ℝ) (ht : t ∉ Ioc r m) : gap t m r = 0 := by
      by_cases ht' : t ≤ m
      · have htr : t ≤ r := le_of_not_gt fun hh => ht ⟨hh,ht'⟩
        simp [gap,ht',hinge,max_eq_right (sub_nonpos.mpr htr)]
      · simp [gap,ht',hinge,max_eq_right (sub_nonpos.mpr (h.trans (le_of_not_ge ht')))]
    have h1 (t : ℝ) (ht : t ∈ Ioc r m) : 1 - r*t⁻¹ = t⁻¹ * gap t m r := by
      have hp := hr.trans_lt ht.1
      rw [gap,ite_eq_left ht.2,hinge,max_eq_left (sub_nonneg.mpr ht.1.le)]
      field_simp
    rw [integrate_gap hr h0 (hi'.sub hi) h1]
    simp only [Pi.sub_apply]
    rw [integral_sub hi' hi,he',he,
      ← inv_div r m,Real.log_inv]
    congr 1
    ring
  · obtain ⟨hi,he⟩ := piece (r:=r) hm.le h (fun e => (hm.ne' e).elim)
    obtain ⟨hi',he'⟩ := hc h
    have h0 (t : ℝ) (ht : t ∉ Ioc m r) : gap t m r = 0 := by
      by_cases ht' : t ≤ m
      · simp [gap,ht',hinge,max_eq_right (sub_nonpos.mpr (ht'.trans h))]
      · have htr : r ≤ t := le_of_not_gt fun hh => ht ⟨lt_of_not_ge ht',hh.le⟩
        simp [gap,ht',hinge,max_eq_right (sub_nonpos.mpr htr)]
    have h1 (t : ℝ) (ht : t ∈ Ioc m r) : r*t⁻¹ - 1 = t⁻¹ * gap t m r := by
      have hp := hm.trans ht.1
      rw [gap,ite_eq_right ht.1.not_ge,hinge,max_eq_left (sub_nonneg.mpr ht.2)]
      field_simp
    rw [integrate_gap hm.le h0 (hi.sub hi') h1]
    simp only [Pi.sub_apply]
    rw [integral_sub hi hi',he',he]
    congr 1
    ring

/-- Nonnegative perspective of the Kullback-Leibler integrand. -/
def divergence (r m : ℝ) : ℝ≥0∞ :=
  if m = 0 then (if r = 0 then 0 else ∞)
  else ENNReal.ofReal (r * Real.log (r/m) - r + m)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {w : X → ℝ} {b : ℝ}

theorem gap_integral (hi : Integrable w μ) (hn : ∀ x, 0 ≤ w x) (hb : 0 ≤ b) :
    Integrable (fun x => gap b (∫ y, w y ∂μ) (w x)) μ ∧
    (∫ x, gap b (∫ y, w y ∂μ) (w x) ∂μ) =
      (∫ x, hinge b (w x) ∂μ) - hinge b (∫ y, w y ∂μ) := by
  let m := ∫ y, w y ∂μ
  have hh := hinge_integrable hi hn hb
  have hf : Integrable (fun x => hinge b (w x) - hinge b m) μ := hh.sub (integrable_const (hinge b m))
  simp_rw [gap_eq]
  by_cases h : b ≤ ∫ y, w y ∂μ
  · simp only [ite_eq_left h]
    refine ⟨hf.sub (hi.sub (integrable_const m)),?_⟩
    have hs : Integrable (fun x => w x - m) μ := hi.sub (integrable_const m)
    rw [integral_sub hf hs,integral_sub hh (integrable_const _),
      integral_sub hi (integrable_const _)]
    simp [m]
  · simp only [ite_eq_right h,sub_zero]
    refine ⟨hf,?_⟩
    rw [integral_sub hh (integrable_const _)]
    simp

theorem mean_gap (hw : Measurable w) (hi : Integrable w μ) (hn : ∀ x, 0 ≤ w x) :
    (∫⁻ x, divergence (w x) (∫ y, w y ∂μ) ∂μ) =
    ∫⁻ b in Ioi (0:ℝ), ENNReal.ofReal b⁻¹ * ENNReal.ofReal
      ((∫ x, hinge b (w x) ∂μ) - hinge b (∫ y, w y ∂μ)) := by
  let m := ∫ y, w y ∂μ
  have hh : ∀ᵐ x ∂μ, divergence (w x) m =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t⁻¹ * ENNReal.ofReal (gap t m (w x)) := by
    rcases (show 0 ≤ m from integral_nonneg hn).eq_or_lt with e|e
    · have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp e.symm
      filter_upwards [hz] with x hx
      have h0 (t : ℝ) : gap t 0 0 = 0 := by rw [gap_eq]; simp
      change w x = 0 at hx
      simp [← e,hx,divergence,h0]
    · apply ae_of_all
      intro x
      rw [scalar_gap e (hn x),divergence,ite_eq_right e.ne']
  rw [lintegral_congr_ae hh,lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    obtain ⟨hi',he⟩ := gap_integral hi hn (le_of_lt ht)
    have hm : Measurable (fun x => ENNReal.ofReal (gap t m (w x))) := by
      unfold gap hinge
      split <;> fun_prop
    rw [lintegral_const_mul _ hm,← he,ofReal_integral_eq_lintegral_ofReal hi'
      (ae_of_all _ fun _ => gap_nn _ _ _)]
  · apply Measurable.aemeasurable
    have hm : Measurable (fun p : X × ℝ => gap p.2 m (w p.1)) := by
      unfold gap hinge
      exact Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) (by fun_prop)
    exact measurable_snd.inv.ennreal_ofReal.mul hm.ennreal_ofReal

end RadialMixture.Sibson
