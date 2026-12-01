module

public import SolvedProblems.InformationDensitySources
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
namespace InformationFluctuations
open Real Set MeasureTheory
open scoped ENNReal

theorem exponential_integrable : Integrable id exponentialLaw := by
  let p : ℝ→ℝ:=(Ioi 0).indicator (fun z=>exp (-z))
  have mp : Measurable p := (measurable_id.neg.exp).indicator measurableSet_Ioi
  have np (z) : 0≤p z := indicator_nonneg (fun _ _=>(exp_pos _).le) _
  have law : exponentialLaw=densityMeasure p := by
    unfold exponentialLaw densityMeasure
    congr 1;funext z
    by_cases h:0<z <;> simp [p,indicator_apply,exponentialKernel,h,ENNReal.ofReal]
  rw [law,density_integrable mp np]
  have ig:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  have g : IntegrableOn (fun x : ℝ=>exp (-x)*x) (Ioi 0) := by simpa [mul_comm] using ig
  apply g.integrable_indicator measurableSet_Ioi |>.congr
  filter_upwards with x;by_cases h:0<x <;> simp [p,indicator_apply,h]

theorem source_mean {n : ℕ} (s : InformationSource n) :
    Integrable id (s.law : Measure ℝ) ∧ (∫x,x ∂(s.law : Measure ℝ))=0 := by
  haveI:=s.probability
  have mz : Measurable s.centered := (s.measurable.log.neg.sub measurable_const).div_const _
  have iz : Integrable s.centered (densityMeasure s.density) := (s.integrable.sub (integrable_const _)).div_const _
  change Integrable id ((densityMeasure s.density).map s.centered) ∧ (∫x,x ∂(densityMeasure s.density).map s.centered)=_
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable mz.aemeasurable).mpr iz,?_⟩
  rw [integral_map (f:=fun z : ℝ=>z) mz.aemeasurable measurable_id.aestronglyMeasurable]
  simp [InformationSource.centered,integral_div,integral_sub s.integrable (integrable_const _)]

theorem perturbed_mean (ν η : ProbabilityMeasure ℝ) (hν : Integrable id (ν : Measure ℝ))
    (hη : Integrable id (η : Measure ℝ)) (t : ℝ) :
    Integrable id (perturbLaw ν η t : Measure ℝ) ∧
      (∫x,x ∂(perturbLaw ν η t : Measure ℝ))=(∫x,x ∂(ν : Measure ℝ))+t*(∫y,y ∂(η : Measure ℝ)) := by
  let scaled :=η.map (t*·)
  have ms : Measurable (fun x : ℝ=>t*x) := measurable_const.mul measurable_id
  have ia : Integrable id (scaled : Measure ℝ) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable ms.aemeasurable).mpr (hη.const_mul _)
  have l := hν.comp_fst (ν:= (scaled : Measure ℝ))
  have r := ia.comp_snd (μ:= (ν : Measure ℝ))
  have ma : Measurable (fun z : ℝ×ℝ=>z.1+z.2) := measurable_fst.add measurable_snd
  change Integrable id (((ν : Measure ℝ).prod (scaled : Measure ℝ)).map _) ∧ _
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable ma.aemeasurable).mpr (l.add r),?_⟩
  change (∫x,x ∂((ν : Measure ℝ).prod (scaled : Measure ℝ)).map (fun z=>z.1+z.2))=_
  rw [integral_map (f:=fun z : ℝ=>z) ma.aemeasurable measurable_id.aestronglyMeasurable,integral_add (f:=fun z : ℝ×ℝ=>z.1) (g:=fun z=>z.2) l r,integral_fun_fst (fun x : ℝ=>x),integral_fun_snd (fun x : ℝ=>x)]
  simp only [probReal_univ,one_smul]
  congr 1
  exact (integral_map ms.aemeasurable measurable_id.aestronglyMeasurable).trans (integral_const_mul ..)
end InformationFluctuations
