module

public import SolvedProblems.InformationSourceProfiles
public import SolvedProblems.InformationSmoothingConvergence

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
theorem affine_volume_image (c : ℝ) {r : ℝ} (hr : 0<r) :
    volume.map (fun y : ℝ=>r⁻¹*(y-c))=(ENNReal.ofReal r) • volume := by
  have hf : (fun y : ℝ=>r⁻¹*(y-c)) = (r⁻¹*·) ∘ (fun y => -c+y) := by funext y;dsimp;ring
  rw [hf,←Measure.map_map (g:=(r⁻¹*·)) (f:=fun y : ℝ => -c+y) (measurable_const_mul _) (measurable_const.add measurable_id),
    (measurePreserving_add_left volume (-c)).map_eq,Real.map_volume_mul_left (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr]

theorem affine_density_image (c : ℝ) {r : ℝ} (hr : 0<r) {q : ℝ→ℝ≥0∞} (mq : Measurable q) :
    (volume.withDensity q).map (fun y : ℝ=>r⁻¹*(y-c))=
      volume.withDensity (fun z => ENNReal.ofReal r*q (c+r*z)) := by
  let S (y : ℝ) := r⁻¹*(y-c)
  let T (z : ℝ) := c+r*z
  have mS : Measurable S := measurable_const.mul (measurable_id.sub measurable_const)
  have mT : Measurable T := measurable_const.add (measurable_const.mul measurable_id)
  have E : (q ∘ T) ∘ S=q := by
    funext y
    dsimp [S,T]
    congr 1;field_simp;ring
  have h:=weighted_image volume mS (mq.comp mT)
  rw [E,show volume.map S=_ from affine_volume_image c hr,withDensity_smul_measure,←withDensity_smul _ (mq.comp mT)] at h
  exact h

namespace InformationSource
variable {n : ℕ} (s : InformationSource n)

def entropy := ∫y,information s.density y ∂densityMeasure s.density
def levelArg (z : ℝ) := s.entropy+sqrt (dim n)*z
def smoothedDensity (z : ℝ) := sqrt (dim n)*exp (-s.levelArg z)*s.levelVol (s.levelArg z)

theorem level_measurable : Measurable (fun a=>volume (levelAbove s.density a)) := by
  apply Monotone.measurable
  intro a b hab
  apply measure_mono
  intro x hx
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hab)) hx

theorem smoothedDensity_law :
    (perturbLaw s.law ⟨exponentialLaw,exp_prob⟩ (sqrt (dim n))⁻¹ : Measure ℝ)=densityMeasure s.smoothedDensity := by
  letI:=exp_prob
  letI:=s.probability
  let r := sqrt (dim n)
  have hr : 0<r := Real.sqrt_pos.mpr (by unfold dim;positivity)
  let S (y : ℝ) := r⁻¹*(y-s.entropy)
  let I (x : Space n) := information s.density x
  have mS : Measurable S := measurable_const.mul (measurable_id.sub measurable_const)
  have mI : Measurable I := s.measurable.log.neg
  have mz : Measurable s.centered := (mI.sub measurable_const).div_const _
  have noise : Measurable (r⁻¹*·) := measurable_const_mul _
  let P := (densityMeasure s.density).prod exponentialLaw
  have eq : (perturbLaw s.law ⟨exponentialLaw,exp_prob⟩ r⁻¹ : Measure ℝ) =
      (P.map (fun z=>I z.1+z.2)).map S := by
    change (((densityMeasure s.density).map s.centered).prod (exponentialLaw.map (r⁻¹*·))).map (fun z=>z.1+z.2)=_
    rw [Measure.map_prod_map _ _ mz noise,Measure.map_map (g:=fun z : ℝ×ℝ => z.1+z.2) (measurable_fst.add measurable_snd) (mz.prodMap noise),
      Measure.map_map (f:=fun z : Space n×ℝ => I z.1+z.2) mS ((mI.comp measurable_fst).add measurable_snd)]
    congr 1;funext z;dsimp [Function.comp_def,InformationSource.centered,S,I,entropy,r]
    ring
  rw [eq,show P.map (fun z=>I z.1+z.2)=_ from smoothed_information s.measurable s.nonnegative,
    show S=(fun y=>r⁻¹*(y-s.entropy)) from rfl,
    affine_density_image s.entropy hr (q:=fun a=>ENNReal.ofReal (exp (-a))*volume (levelAbove s.density a)) (((measurable_id.neg.exp).ennreal_ofReal).mul s.level_measurable)]
  congr 1;funext z
  change ENNReal.ofReal r*(ENNReal.ofReal (exp (-s.levelArg z))*volume (levelAbove s.density (s.levelArg z)))=
    ENNReal.ofReal (r*exp (-s.levelArg z)*s.levelVol (s.levelArg z))
  rw [ENNReal.ofReal_mul (mul_nonneg hr.le (exp_pos _).le),ENNReal.ofReal_mul hr.le,
    levelVol,Measure.real,ENNReal.ofReal_toReal (s.level_finite _),mul_assoc]

end InformationSource
end InformationFluctuations
