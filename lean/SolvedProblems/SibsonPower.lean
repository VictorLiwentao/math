module

public import SolvedProblems.RadialMixtureMajorization
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Integral comparison of powers from the hinge order. All outer power
integrals take values in the extended nonnegative reals. In particular
no additional integrability of the power is required.
-/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open Set MeasureTheory Real Filter
open scoped ENNReal

theorem power_interval {x s : ℝ} (hx : 0 < x) (hs : -1 < s) :
    IntegrableOn (fun b => b^s) (Ioc 0 x) volume ∧
      (∫ b in Ioc 0 x, b^s) = x^(s+1)/(s+1) := by
  constructor
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr hs
  · rw [← intervalIntegral.integral_of_le hx.le,integral_rpow (Or.inl hs),
      Real.zero_rpow (by linarith : s + 1 ≠ 0),sub_zero]

theorem split_power {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    IntegrableOn (fun b : ℝ => b^(p-2) * b) (Ioc 0 x) volume ∧
      (∫ b in Ioc 0 x, b^(p-2) * b) = x^p / p := by
  obtain ⟨hi,he⟩ := power_interval hx (show -1 < p-1 by linarith)
  have hs : EqOn (fun b : ℝ => b^(p-1)) (fun b => b^(p-2) * b) (Ioc 0 x) := by
    intro b hb
    dsimp only
    rw [show p-1 = (p-2)+1 by ring, Real.rpow_add hb.1, Real.rpow_one]
  exact ⟨hi.congr_fun hs measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc hs.symm).trans (by simpa using he)⟩

theorem hinge_integral {x p : ℝ} (hx : 0 < x) (hp : 1 < p) :
    IntegrableOn (fun b : ℝ => b^(p-2) * hinge b x) (Ioi 0) volume ∧
      (∫ b in Ioi (0:ℝ), b^(p-2) * hinge b x) = x^p / (p*(p-1)) := by
  obtain ⟨hi,he⟩ := power_interval hx (show -1 < p-2 by linarith)
  obtain ⟨hi',he'⟩ := split_power hx (show 0 < p by linarith)
  let f := fun b : ℝ => b^(p-2) * hinge b x
  have hlo : EqOn f (fun b : ℝ => b^(p-2)*x - b^(p-2)*b) (Ioc 0 x) := by
    intro b hb
    dsimp only [f,hinge]
    rw [max_eq_left (sub_nonneg.mpr hb.2),mul_sub]
  have hhi : EqOn f (fun _ => 0) (Ioi x) := by
    intro b hb
    dsimp only [f,hinge]
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hb)),mul_zero]
  have il := IntegrableOn.congr_fun ((hi.mul_const x).sub hi') hlo.symm measurableSet_Ioc
  have ir : IntegrableOn f (Ioi x) volume :=
    IntegrableOn.congr_fun (integrable_zero _ _ _) hhi.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hx.le]
  refine ⟨il.union ir,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi il ir,
    setIntegral_congr_fun measurableSet_Ioc hlo,setIntegral_congr_fun measurableSet_Ioi hhi,
    integral_zero,add_zero,integral_sub (hi.mul_const x) hi',integral_mul_const,he,he',
    show p-2+1 = p-1 by ring, Real.rpow_sub_one hx.ne']
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 < p := by linarith
  field_simp
  ring

theorem min_integral {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (hp' : p < 1) :
    IntegrableOn (fun b : ℝ => b^(p-2) * min x b) (Ioi 0) volume ∧
      (∫ b in Ioi (0:ℝ), b^(p-2) * min x b) = x^p / (p*(1-p)) := by
  obtain ⟨hi,he⟩ := split_power hx hp
  have h2 : p-2 < -1 := by linarith
  have hj := integrableOn_Ioi_rpow_of_lt h2 hx
  let f := fun b : ℝ => b^(p-2) * min x b
  have hlo : EqOn f (fun b : ℝ => b^(p-2)*b) (Ioc 0 x) :=
    fun b hb => by simp [f,min_eq_right hb.2]
  have hhi : EqOn f (fun b : ℝ => b^(p-2)*x) (Ioi x) :=
    fun b hb => by simp [f,min_eq_left (le_of_lt hb)]
  have il := hi.congr_fun hlo.symm measurableSet_Ioc
  have ir := IntegrableOn.congr_fun (hj.mul_const x) hhi.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hx.le]
  refine ⟨il.union ir,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi il ir,
    setIntegral_congr_fun measurableSet_Ioc hlo,setIntegral_congr_fun measurableSet_Ioi hhi,
    he,integral_mul_const,integral_Ioi_rpow_of_lt h2 hx,
    show p-2+1 = p-1 by ring, Real.rpow_sub_one hx.ne',
    show p-1 = -(1-p) by ring,div_neg]
  have h1 : 0 < 1-p := by linarith
  field_simp
  ring

def Represents (φ : ℝ → ℝ → ℝ) (p c : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → IntegrableOn (fun b : ℝ => b^(p-2) * φ b x) (Ioi 0) volume ∧
    (∫ b in Ioi (0:ℝ), b^(p-2) * φ b x) = x^p / c

theorem hinge_repr {p : ℝ} (hp : 1 < p) : Represents hinge p (p*(p-1)) := by
  intro x hx
  rcases hx.eq_or_lt with h|h
  · subst x
    have hz : EqOn (fun b : ℝ => b^(p-2) * hinge b 0) (fun _ => 0) (Ioi 0) := by
      intro b hb
      simp [hinge,show 0 ≤ b from le_of_lt hb]
    refine ⟨IntegrableOn.congr_fun (integrable_zero _ _ _) hz.symm measurableSet_Ioi,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hz,integral_zero,zero_rpow (by linarith : p ≠ 0),
      zero_div]
  exact hinge_integral h hp

theorem min_repr {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Represents (fun b x => min x b) p (p*(1-p)) := by
  intro x hx
  rcases hx.eq_or_lt with h|h
  · subst x
    have hz : EqOn (fun b : ℝ => b^(p-2) * min 0 b) (fun _ => 0) (Ioi 0) := by
      intro b hb
      simp [min_eq_left (le_of_lt hb)]
    refine ⟨IntegrableOn.congr_fun (integrable_zero _ _ _) hz.symm measurableSet_Ioi,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hz,integral_zero,zero_rpow hp.ne',zero_div]
  exact min_integral h hp hp'

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p c : ℝ} {φ : ℝ → ℝ → ℝ}

theorem power_identity (hp : 0 < p) (hc : 0 < c)
    (hrep : Represents φ p c) (hm : Measurable (Function.uncurry φ))
    (hn : ∀ b x, 0 < b → 0 ≤ x → 0 ≤ φ b x)
    (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) =
      ∫⁻ b in Ioi (0:ℝ), ENNReal.ofReal (c*b^(p-2)) *
        ∫⁻ x, ENNReal.ofReal (φ b (f x)) ∂μ := by
  let W := fun b : ℝ => ENNReal.ofReal (c*b^(p-2))
  have h : ∀ x, ENNReal.ofReal (f x)^p =
      ∫⁻ b in Ioi (0:ℝ), W b * ENNReal.ofReal (φ b (f x)) := by
    intro x
    obtain ⟨hi,he⟩ := hrep _ (hf₀ x)
    rw [ENNReal.ofReal_rpow_of_nonneg (hf₀ x) hp.le]
    have hh := ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with b hb
        exact mul_nonneg hc.le (mul_nonneg (rpow_nonneg (le_of_lt hb) _) (hn _ _ hb (hf₀ x))))
    rw [integral_const_mul,he,mul_div_cancel₀ _ hc.ne'] at hh
    rw [hh]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with b hb
    rw [← mul_assoc,ENNReal.ofReal_mul (mul_nonneg hc.le (rpow_nonneg (le_of_lt hb) _))]
  simp_rw [h]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro b
    exact lintegral_const_mul _ ((hm.comp (measurable_const.prodMk hf)).ennreal_ofReal)
  · apply Measurable.aemeasurable
    exact ((by unfold W; fun_prop : Measurable W).comp measurable_snd).mul
      ((hm.comp (measurable_snd.prodMk (hf.comp measurable_fst))).ennreal_ofReal)

omit [SFinite μ] in
theorem hinge_integrable {f : X → ℝ} (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : 0 ≤ b) : Integrable (fun x => hinge b (f x)) μ := by
  apply hi.mono' ((hi.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
    aestronglyMeasurable_const)
  exact ae_of_all _ fun x => by
    change ‖hinge b (f x)‖ ≤ f x
    rw [Real.norm_eq_abs,hinge,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hb) (hn _)

theorem min_eq (x b : ℝ) : min x b = x - hinge b x := by
  unfold hinge
  rcases le_total x b with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f g : E → ℝ} {p : ℝ}

theorem major_power_gt (hp : 1 < p) (h : Majorizes f g)
    (hf : Measurable f) (hg : Measurable g)
    (hif : Integrable f) (hig : Integrable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (f x)^p) ≤ ∫⁻ x, ENNReal.ofReal (g x)^p := by
  have hp' := zero_lt_one.trans hp
  have hh := power_identity hp' (mul_pos hp' (sub_pos.mpr hp)) (hinge_repr hp)
    (by unfold Function.uncurry hinge; fun_prop) (fun _ _ _ _ => le_max_right _ _)
    (μ := (volume : Measure E))
  rw [hh f hf hf₀,hh g hg hg₀]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with b hb
  have hb' : 0 ≤ b := le_of_lt hb
  apply mul_le_mul_right
  rw [← ofReal_integral_eq_lintegral_ofReal (hinge_integrable hif hf₀ hb')
        (ae_of_all _ (fun _ => le_max_right _ _)),
      ← ofReal_integral_eq_lintegral_ofReal (hinge_integrable hig hg₀ hb')
        (ae_of_all _ (fun _ => le_max_right _ _))]
  exact ENNReal.ofReal_le_ofReal (h.2 b hb')

theorem major_power_lt (hp : 0 < p) (hp' : p < 1) (h : Majorizes f g)
    (hf : Measurable f) (hg : Measurable g)
    (hif : Integrable f) (hig : Integrable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x)^p) ≤ ∫⁻ x, ENNReal.ofReal (f x)^p := by
  have hh := power_identity hp (mul_pos hp (sub_pos.mpr hp')) (min_repr hp hp')
    (by unfold Function.uncurry; fun_prop) (fun _ _ hb hx => le_min hx hb.le)
    (μ := (volume : Measure E))
  rw [hh f hf hf₀,hh g hg hg₀]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with b hb
  have hb' : 0 ≤ b := le_of_lt hb
  apply mul_le_mul_right
  have eval (v : E → ℝ) (hi : Integrable v) (hn : ∀ x, 0 ≤ v x) :
      (∫⁻ x, ENNReal.ofReal (min (v x) b)) =
        ENNReal.ofReal ((∫ x, v x) - ∫ x, hinge b (v x)) := by
    have ha := hinge_integrable hi hn hb'
    rw [← integral_sub hi ha]
    symm
    simp_rw [min_eq]
    apply ofReal_integral_eq_lintegral_ofReal (hi.sub ha)
    exact ae_of_all _ fun x => by
      change 0 ≤ v x - hinge b (v x)
      rw [← min_eq]
      exact le_min (hn x) hb'
  rw [eval f hif hf₀,eval g hig hg₀,h.1]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h.2 b hb') _)

end RadialMixture.Sibson
