module
public import SolvedProblems.WetHullDefinitions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace WetHull
namespace Shell
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Topology Pointwise ContDiff
abbrev Plane := Space 2
abbrev Sphere := Metric.sphere (0:Plane) 1
abbrev Ray := Set.Ioi (0:ℝ)
def surface : Measure Sphere := (volume : Measure Plane).toSphere
instance : IsFiniteMeasure surface := inferInstanceAs (IsFiniteMeasure (Measure.toSphere _))
theorem surface_pos : 0<surface univ := by
  exact Measure.measure_univ_pos.mpr ((volume : Measure Plane).toSphere_ne_zero)
def angular : Measure Sphere := (surface univ)⁻¹ • surface
instance : IsProbabilityMeasure angular where
  measure_univ := by simp [angular,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel surface_pos.ne' (measure_ne_top _ _)]
theorem unit (v : Sphere) : ‖(v:Plane)‖=1 := by simpa using v.property
instance : NullSingletonClass surface where
  measure_singleton v := by
    let L := Submodule.span ℝ ({(v : Plane)} : Set Plane)
    have proper : L≠⊤ := by
      intro top
      have h := finrank_span_le_card (R:=ℝ) ({(v:Plane)} : Set Plane)
      change Module.finrank ℝ L≤_ at h
      rw [top,finrank_top] at h
      simpa using h
    have sub : Ioo (0:ℝ) 1 • ((↑) '' ({v}:Set Sphere) : Set Plane) ⊆ L := by
      rintro _ ⟨a,_,_,⟨w,hw,rfl⟩,rfl⟩
      exact L.smul_mem a (Submodule.subset_span (by subst w; exact mem_singleton _))
    rw [surface,Measure.toSphere_apply' _ (measurableSet_singleton _),measure_mono_null sub (Measure.addHaar_submodule volume L proper),mul_zero]
instance : NullSingletonClass angular where
  measure_singleton v := by simp [angular,Measure.smul_apply]

/-- Small caps have uniformly small angular probability in every direction. -/
theorem small_balls {ε : ℝ} (pos : 0<ε) : ∃ δ>0,∀ v : Sphere,angular.real (ball v δ)<ε := by
  have openCover (v : Sphere) : ∃ U : Set Sphere,v∈U ∧ IsOpen U ∧ angular U<ENNReal.ofReal ε := by
    obtain ⟨U,incl,op,lt⟩ := (isCompact_singleton (x:=v)).exists_isOpen_lt_of_lt (μ:=angular)
      (ENNReal.ofReal ε) (by simpa using (ENNReal.ofReal_pos.mpr pos))
    exact ⟨U,incl (mem_singleton v),op,lt⟩
  choose U contains op bounds using openCover
  obtain ⟨δ,posδ,hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X:=Sphere)) op
    (show univ ⊆ ⋃ i,U i from fun x _ => mem_iUnion.mpr ⟨x,contains x⟩)
  refine ⟨δ,posδ,fun v => ?_⟩
  obtain ⟨z,hz⟩ := hδ v (mem_univ v)
  have lt := (measure_mono hz).trans_lt (bounds z)
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr lt |>.trans_eq (ENNReal.toReal_ofReal pos.le)

/-- A cap cut at one half the radius has uniformly positive angular mass. -/
theorem big_balls : ∃ b>0,∀ v : Sphere,b≤angular.real (ball v 1) := by
  have raw (v : Sphere) := Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball
    (volume : Measure Plane) (x:=v) (zero_lt_one : (0:ℝ)<1)
  let b := (Measure.toSphereBallBound (Module.finrank ℝ Plane) 1:ℝ≥0∞) * volume (ball (0:Plane) 1)
  have pos : 0<b := ENNReal.mul_pos (by exact_mod_cast (Measure.toSphereBallBound_pos (Module.finrank ℝ Plane) 1).ne')
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have fin : b≠⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
  refine ⟨(surface univ)⁻¹.toReal * b.toReal,?_,fun v => ?_⟩
  · exact mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr surface_pos.ne'))
      (ENNReal.toReal_pos pos.ne' fin)
  · rw [angular,measureReal_ennreal_smul_apply]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (raw v)) ENNReal.toReal_nonneg

def rayPoint (p : Sphere × Ray) : Plane := (p.2:ℝ) • (p.1:Plane)
theorem rayPoint_meas : Measurable rayPoint := by unfold rayPoint;fun_prop
theorem rayPoint_norm (p : Sphere × Ray) : ‖rayPoint p‖ = (p.2:ℝ) := by
  simp [rayPoint,norm_smul,Real.norm_eq_abs,abs_of_pos p.2.2,unit]
def polarLaw (ρ : Measure Ray) : Measure Plane := (angular.prod ρ).map rayPoint
instance (ρ : Measure Ray) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (polarLaw ρ) := (Measure.isProbabilityMeasure_map_iff rayPoint_meas.aemeasurable).mpr inferInstance
theorem rayPoint_mp : MeasurePreserving rayPoint (surface.prod (Measure.volumeIoiPow 1)) volume := by
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd Plane).toMeasurableEquiv (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Plane))
  have hq := measurePreserving_subtype_coe (μa:= (volume:Measure Plane)) (measurableSet_singleton (0:Plane)).compl
  rw [restrict_compl_singleton] at hq
  unfold rayPoint surface
  simpa [Function.comp_def,homeomorphUnitSphereProd_symm_apply_coe] using hq.comp hp

abbrev radialBase : Measure Ray := Measure.volumeIoiPow 1
theorem polar_density {f : ℝ→ℝ} (hm : Measurable f) :
    polarLaw (radialBase.withDensity (fun r : Ray => ENNReal.ofReal (f r))) =
      volume.withDensity (fun x : Plane => (surface univ)⁻¹ * ENNReal.ofReal (f ‖x‖)) := by
  have hf : Measurable (fun r : Ray => ENNReal.ofReal (f r)) := (hm.comp measurable_subtype_coe).ennreal_ofReal
  have hg : Measurable (fun x : Plane => ENNReal.ofReal (f ‖x‖)) := (hm.comp continuous_norm.measurable).ennreal_ofReal
  ext A ha
  rw [polarLaw,Measure.map_apply rayPoint_meas ha,angular,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul,
    MeasureTheory.prod_withDensity_right hf,withDensity_apply _ (rayPoint_meas ha),withDensity_apply _ ha,
    lintegral_const_mul _ hg]
  congr 1
  simpa only [rayPoint_norm,Function.comp_apply] using
    (rayPoint_mp.setLIntegral_comp_preimage ha hg)
end Shell
end WetHull
