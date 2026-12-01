module

public import SolvedProblems.WetHullExponential
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Topology InnerProductSpace
variable {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
def proj (u x : Space d) : ℝ := ⟪u,x⟫_ℝ
theorem proj_cont (u : Space d) : Continuous (proj u) := continuous_const.inner continuous_id

theorem cumulative_upper (ν : Measure ℝ) [IsProbabilityMeasure ν] : UpperSemicontinuous (cdf ν) := by
  intro x b hb
  rw [← (cdf ν).iInf_Ioi_eq x] at hb
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Iio_mem_nhds t.property] with z hz
  exact ((cdf ν).mono (le_of_lt hz)).trans_lt ht

theorem depth_upper : UpperSemicontinuous (depth μ) := by
  apply upperSemicontinuous_ciInf (fun x => ⟨0,Set.forall_mem_range.mpr fun u => measureReal_nonneg⟩)
  intro u
  let f := proj (-u)
  have hf : Continuous f := proj_cont _
  haveI : IsProbabilityMeasure (μ.map f) := inferInstance
  have eq (x : Space d) : μ.real {z | 0≤⟪u,z-x⟫_ℝ} = cdf (μ.map f) (f x) := by
    rw [cdf_eq_real,map_measureReal_apply hf.measurable measurableSet_Iic]
    congr 1
    ext z
    simp [f,proj,inner_sub_right,sub_nonneg]
  simpa only [eq,Function.comp_def] using! (cumulative_upper (μ.map f)).comp hf

theorem generic_projection [NullSingletonClass μ] :
    ∃ u : Space d, NullSingletonClass (μ.map (proj u)) := by
  have pairs : ∀ᵐ w ∂μ.prod μ, w.1≠w.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    exact (Measure.ae_ne μ x).mono fun _ h => Ne.symm h
  have orth (w : Space d × Space d) (hne : w.1≠w.2) :
      ∀ᵐ u ∂volume, proj u w.1 ≠ proj u w.2 := by
    let v := w.1-w.2
    let K := LinearMap.ker (innerSL ℝ v).toLinearMap
    have hv : v≠0 := sub_ne_zero.mpr hne
    have proper : K ≠ ⊤ := by
      intro e
      have mem : v∈K := e ▸ Submodule.mem_top
      have hz : ⟪v,v⟫_ℝ=0 := mem
      exact hv (inner_self_eq_zero.mp hz)
    have hz := Measure.addHaar_submodule (volume : Measure (Space d)) K proper
    rw [ae_iff]
    apply measure_mono_null _ hz
    intro u hu
    change ⟪v,u⟫_ℝ=0
    rw [real_inner_comm]; change ⟪u,w.1-w.2⟫_ℝ=0
    rw [inner_sub_right,sub_eq_zero]
    exact not_ne_iff.mp hu
  have m : MeasurableSet {p : (Space d × Space d) × Space d |
        proj p.2 p.1.1 ≠ proj p.2 p.1.2} := by
    apply MeasurableSet.compl
    exact measurableSet_eq_fun ((continuous_snd.inner continuous_fst.fst).measurable)
      ((continuous_snd.inner continuous_fst.snd).measurable)
  have h := (Measure.ae_ae_comm m).mp (pairs.mono orth)
  obtain ⟨u,hu⟩ := h.exists
  refine ⟨u,⟨fun v => ?_⟩⟩
  let A := proj u ⁻¹' {v}
  have sub : A ×ˢ A ⊆ {p : Space d × Space d | ¬proj u p.1 ≠ proj u p.2} := by
    intro p hp h
    exact h ((show proj u p.1=v from hp.1).trans (show proj u p.2=v from hp.2).symm)
  have zero := measure_mono_null sub (ae_iff.mp hu)
  rw [Measure.prod_prod] at zero
  rw [Measure.map_apply (proj_cont u).measurable (measurableSet_singleton _)]
  exact (mul_eq_zero.mp zero).elim id id

theorem cdf_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] : Continuous (cdf ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf ν).rightLim_eq]
  have h := (cdf ν).measure_singleton x
  rw [measure_cdf,measure_singleton] at h
  have hle := ENNReal.ofReal_eq_zero.mp h.symm
  exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (sub_nonpos.mp hle)

theorem wet_lower [NullSingletonClass μ] (t : ℝ) (ht : 0<t) (h1 : t<1) : t ≤ wetMass μ t := by
  obtain ⟨u,hu⟩ := generic_projection μ
  let ν := μ.map (proj u)
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map (proj u)))
  haveI : NullSingletonClass ν := hu
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const ht).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt h1).exists
  obtain ⟨c,hc⟩ := intermediate_value_univ a b (cdf_continuous ν) (show t ∈ Set.Icc _ _ from ⟨ha.le,hb.le⟩)
  have eq : μ.real (proj u ⁻¹' Iic c) = t := by
    rw [←hc,cdf_eq_real,map_measureReal_apply (proj_cont u).measurable measurableSet_Iic]
  rw [←eq]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change depth μ x ≤ μ.real (proj u ⁻¹' Iic c)
  apply (ciInf_le ⟨0,Set.forall_mem_range.mpr fun w => measureReal_nonneg⟩ (-u)).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change proj u z ≤ c
  have h : proj u z ≤ proj u x := by simpa [proj,inner_neg_left,inner_sub_right] using hz
  exact h.trans hx

end WetHull
