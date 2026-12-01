module

public import SolvedProblems.InformationProfileSources
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Filter
open scoped ENNReal
def exponentialKernel (u s : ℝ) : ℝ≥0∞ :=
  if u<s then ENNReal.ofReal (exp (u-s)) else 0
def exponentialLaw := volume.withDensity (exponentialKernel 0)

theorem kernel_meas : Measurable (Function.uncurry exponentialKernel) := by
  change Measurable (fun p : ℝ×ℝ => if p.1<p.2 then ENNReal.ofReal (exp (p.1-p.2)) else 0)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (measurable_fst.sub measurable_snd).exp.ennreal_ofReal measurable_const

theorem exp_prob : IsProbabilityMeasure exponentialLaw := by
  apply isProbabilityMeasure_iff.mpr
  rw [exponentialLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h : exponentialKernel 0=(Ioi (0:ℝ)).indicator (fun s=>ENNReal.ofReal (exp (-s))) := by
    funext s;by_cases h:0<s <;> simp [exponentialKernel,indicator_apply,h]
  rw [h,lintegral_indicator measurableSet_Ioi,←ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]
  · exact integrableOn_exp_neg_Ioi 0
  · exact ae_of_all _ fun _ => (exp_pos _).le

theorem translated_exponential (u : ℝ) :
    exponentialLaw.map (fun y => u+y) = volume.withDensity (exponentialKernel u) := by
  have h : (exponentialKernel u ∘ fun y => u+y)=exponentialKernel 0 := by
    funext y
    simp [exponentialKernel]
  have H := weighted_image (volume : Measure ℝ) (g:=fun y : ℝ => u+y) (f:=exponentialKernel u) (measurable_const.add measurable_id)
    (kernel_meas.comp (measurable_const.prodMk measurable_id) : Measurable (exponentialKernel u))
  rw [h,(measurePreserving_add_left volume u).map_eq] at H
  exact H

def levelAbove {E : Type*} (p : E→ℝ) (s : ℝ) := {x | exp (-s)<p x}

theorem exp_info_cancel {E : Type*} {p : E→ℝ} (nn : ∀x,0≤p x) (x : E) (s : ℝ) :
    ENNReal.ofReal (p x)*exponentialKernel (information p x) s =
      (levelAbove p s).indicator (fun _ => ENNReal.ofReal (exp (-s))) x := by
  classical
  by_cases h : p x=0
  · simp [h,levelAbove,not_lt_of_ge (exp_pos _).le]
  have pos := lt_of_le_of_ne (nn x) (Ne.symm h)
  have cmp : information p x<s ↔ x∈levelAbove p s := by
    change -log (p x)<s ↔ exp (-s)<p x
    rw [←lt_log_iff_exp_lt pos];constructor <;> intro hx <;> linarith
  by_cases hz : x∈levelAbove p s
  · rw [exponentialKernel,if_pos (cmp.mpr hz),indicator_of_mem hz,←ENNReal.ofReal_mul pos.le]
    congr 1
    rw [information,sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log pos]
    field_simp
  · simp [exponentialKernel,cmp,hz]

/-- The distribution of information plus an independent standard exponential has
density e⁻ˢ times the Lebesgue volume of the corresponding strict level set. -/
theorem smoothed_information {E : Type*} [MeasureSpace E] [SFinite (volume : Measure E)]
    {p : E→ℝ} (mp : Measurable p) (nn : ∀x,0≤p x) :
    ((densityMeasure p).prod exponentialLaw).map (fun z => information p z.1+z.2) =
      volume.withDensity (fun s => ENNReal.ofReal (exp (-s))*volume (levelAbove p s)) := by
  classical
  letI := exp_prob
  letI : SFinite (densityMeasure p) := by
    unfold densityMeasure;infer_instance
  have mU : Measurable (information p) := mp.log.neg
  have mF : Measurable (fun z : E×ℝ => information p z.1+z.2) := (mU.comp measurable_fst).add measurable_snd
  ext1 T hT
  rw [Measure.map_apply mF hT,Measure.prod_apply (mF hT),withDensity_apply _ hT]
  have inner (x : E) : exponentialLaw (Prod.mk x ⁻¹' ((fun z : E×ℝ=>information p z.1+z.2) ⁻¹' T)) =
      ∫⁻ s in T,exponentialKernel (information p x) s := by
    rw [←withDensity_apply _ hT,←translated_exponential,Measure.map_apply (by fun_prop : Measurable (fun y : ℝ => information p x+y)) hT];rfl
  simp_rw [inner]
  let f (x : E) (s : ℝ) := exponentialKernel (information p x) s
  have mf : Measurable (Function.uncurry f) := kernel_meas.comp ((mU.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap mf.aemeasurable]
  apply lintegral_congr;intro s
  change (∫⁻ x,exponentialKernel (information p x) s ∂(densityMeasure p)) = _
  rw [densityMeasure,lintegral_withDensity_eq_lintegral_mul _ (g:=fun x=>exponentialKernel (information p x) s) mp.real_toNNReal.coe_nnreal_ennreal
    (kernel_meas.comp (mU.prodMk measurable_const) : Measurable (fun x => exponentialKernel (information p x) s))]
  change (∫⁻ x, ENNReal.ofReal (p x)*exponentialKernel (information p x) s) = _
  simp_rw [exp_info_cancel nn]
  have ml : MeasurableSet (levelAbove p s) := measurableSet_lt measurable_const mp
  rw [lintegral_indicator ml,lintegral_const,Measure.restrict_apply_univ]

end InformationFluctuations
