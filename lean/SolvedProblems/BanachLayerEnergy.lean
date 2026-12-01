module

public import SolvedProblems.BanachFiniteCutEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open Finset MeasureTheory Real Set Filter
open scoped ENNReal
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def cutStrip (f g : Ω → ℝ) := {z : Ω × ℝ | f z.1 < z.2 ∧ z.2 ≤ g z.1}
theorem cutStrip_meas {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (cutStrip f g) :=
  (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hg.comp measurable_fst))

theorem cutStrip_volume (μ : Measure Ω) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (g-f) μ) (hfg : f ≤ g) :
    μ.prod volume (cutStrip f g) = ENNReal.ofReal (∫ z, (g z - f z) ∂μ) := by
  change μ.prod volume (cutStrip f g) = ENNReal.ofReal (∫ z, (g-f) z ∂μ)
  rw [Measure.prod_apply (cutStrip_meas hf hg),ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => sub_nonneg.mpr (hfg z))]
  apply lintegral_congr; intro z
  have h : Prod.mk z ⁻¹' cutStrip f g = Ioc (f z) (g z) := by ext y; rfl
  rw [h,Real.volume_Ioc]; rfl

theorem layer_energy_bound (μ : Measure Ω) (f : I → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i) μ)
    (hg : Measurable g) (hgi : Integrable g μ) (hn : ∀ z, 0 ≤ g z)
    (bound : ∀ i z, |f i z| ≤ g z) (a : I → ℝ) :
    exp (-(2*∫ z,g z ∂μ))*(∑ i,a i)^2 ≤
      ∑ i, ∑ j, a i*a j*exp (-(∫ z, |f i z-f j z| ∂μ)) := by
  classical
  let ν := (μ.prod volume).restrict (cutStrip (-g) g)
  have total : ν univ = ENNReal.ofReal (2*∫ z,g z ∂μ) := by
    change (μ.prod volume).restrict _ univ = _
    rw [Measure.restrict_apply_univ,cutStrip_volume μ hg.neg hg (hgi.sub hgi.neg)
      (fun z => neg_le_self (hn z))]
    congr 1
    simp_rw [Pi.neg_apply,sub_neg_eq_add]
    rw [integral_add hgi hgi]; ring
  letI : IsFiniteMeasure ν := ⟨by rw [total]; exact ENNReal.ofReal_lt_top⟩
  let flags (z : Ω × ℝ) (i : I) : Bool := decide (z.2 ≤ f i z.1)
  have hm : Measurable flags := Measurable.of_eval fun i => measurable_to_bool (by
    have eq : (fun z : Ω × ℝ => flags z i) ⁻¹' {true} = {z | z.2 ≤ f i z.1} := by ext; simp [flags]
    rw [eq]
    exact measurableSet_le measurable_snd ((hf i).comp measurable_fst))
  have cut (i j : I) : ν.real {z | flags z i ≠ flags z j} = ∫ z, |f i z-f j z| ∂μ := by
    let lo := f i ⊓ f j
    let hi := f i ⊔ f j
    have eqset : {z | flags z i ≠ flags z j} = cutStrip lo hi := by
      ext z
      change (decide (z.2 ≤ f i z.1) ≠ decide (z.2 ≤ f j z.1)) ↔
        min (f i z.1) (f j z.1) < z.2 ∧ z.2 ≤ max (f i z.1) (f j z.1)
      by_cases hi' : z.2 ≤ f i z.1 <;> by_cases hj' : z.2 ≤ f j z.1 <;>
        simp [hi',hj',min_lt_iff,le_max_iff,lt_iff_not_ge,-not_le]
    have sub : cutStrip lo hi ⊆ cutStrip (-g) g := by
      intro z hz
      obtain ⟨hl,hu⟩ := hz
      have bi := abs_le.mp (bound i z.1)
      have bj := abs_le.mp (bound j z.1)
      exact ⟨lt_of_le_of_lt (le_min bi.1 bj.1) hl,hu.trans (max_le bi.2 bj.2)⟩
    have diff : hi - lo = fun z => |f i z-f j z| := by
      funext z
      change max (f i z) (f j z) - min (f i z) (f j z) = |f i z-f j z|
      cases le_total (f i z) (f j z) with
      | inl h => simp [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      | inr h => simp [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    have it : Integrable (hi-lo) μ := diff ▸ ((hfi i).sub (hfi j)).abs
    rw [eqset,measureReal_def]
    change (((μ.prod volume).restrict (cutStrip (-g) g)) (cutStrip lo hi)).toReal = _
    rw [Measure.restrict_apply (cutStrip_meas (f:=lo) (g:=hi) ((hf i).min (hf j)) ((hf i).max (hf j))),
      inter_eq_left.mpr sub,cutStrip_volume (f:=lo) (g:=hi) μ ((hf i).min (hf j)) ((hf i).max (hf j)) it
        (inf_le_left.trans le_sup_left)]
    change (ENNReal.ofReal (∫ z,(hi-lo) z ∂μ)).toReal = _
    rw [diff,ENNReal.toReal_ofReal (integral_nonneg (fun z => abs_nonneg _))]
  have mass : ν.real univ = 2*∫ z,g z ∂μ := by
    rw [measureReal_def,total,ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg hn))]
  simpa only [mass,cut] using measurable_cut_bound ν flags hm a
end BanachMagnitude
