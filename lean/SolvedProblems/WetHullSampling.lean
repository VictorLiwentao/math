module

public import SolvedProblems.WetHullDefinitions

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}

theorem missing_iff {x : Space d} {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → Space d) :
    x ∉ hull P ↔ 0 < gap x P := by
  exact (hull_compact P).isClosed.notMem_iff_infDist_pos (hull_ne P)

theorem gap_meas {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) :
    Measurable (fun P : ι → Space d => gap x P) :=
  ((gap_continuous (d:=d) (ι:=ι)).comp (continuous_const.prodMk continuous_id)).measurable
theorem missing_meas {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) :
    MeasurableSet {P : ι → Space d | x ∉ hull P} := by
  simp_rw [missing_iff]; exact measurableSet_lt measurable_const (gap_meas x)
theorem better_meas {n : ℕ} [NeZero n] (x : Space d) (i : Fin (n+1)) :
    MeasurableSet {P : Fin (n+1) → Space d | gap x P < gap x (P ∘ i.succAbove)} :=
  measurableSet_lt (gap_meas x) ((gap_meas x).comp (Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)))

theorem gap_insert {n : ℕ} (x z : Space d) (P : Fin n → Space d) (i : Fin (n+1)) :
    gap x (i.insertNth z P) = gap x (Fin.cons z P) := by
  simp only [gap,hull,Fin.range_insertNth,Fin.range_cons]
  rfl

theorem depth_le_chance (μ : Measure (Space d)) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    (x : Space d) (P : Fin n → Space d) (miss : x∉hull P) :
    depth μ x ≤ μ.real {z | gap x (Fin.cons z P)<gap x P} := by
  obtain ⟨u,_,hu⟩ := improving_halfspace P miss
  exact (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩ u).trans
    (measureReal_mono (fun z hz => hu z hz))

theorem deletion_probability (μ : Measure (Space d)) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    (x : Space d) (i : Fin (n+1)) :
    (iid μ (n+1)).real {P | gap x P < gap x (P ∘ i.succAbove)} =
      ∫ P, μ.real {z | gap x (Fin.cons z P) < gap x P} ∂iid μ n := by
  let B := {P : Fin (n+1) → Space d | gap x P < gap x (P ∘ i.succAbove)}
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space d) i
  have hp := (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
  have hB : MeasurableSet B := better_meas x i
  rw [← integral_indicator_one hB,← hp.integral_comp']
  let f := fun t : Space d × (Fin n → Space d) => B.indicator (fun _ => (1:ℝ)) (E.symm t)
  have hf : Integrable f (μ.prod (iid μ n)) := (hp.integrable_comp_emb E.symm.measurableEmbedding).mpr ((integrable_const (1:ℝ)).indicator hB)
  change (∫ t, f t ∂μ.prod (iid μ n)) = _
  rw [integral_prod_symm f hf]
  apply integral_congr_ae; filter_upwards with P
  have hm : MeasurableSet {z | gap x (Fin.cons z P) < gap x P} := by
    apply measurableSet_lt _ measurable_const
    apply (gap_meas x).comp
    apply Measurable.of_eval; intro j; refine Fin.cases ?_ (fun k => ?_) j
    · exact measurable_id
    · exact measurable_const
  rw [← integral_indicator_one hm]
  apply integral_congr_ae; filter_upwards with z
  simp only [f,E,B,Set.indicator,Set.mem_setOf_eq,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Function.comp_def,Fin.insertNth_apply_succAbove,gap_insert,Pi.one_apply]

end WetHull
