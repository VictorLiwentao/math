module

public import SolvedProblems.WetHullSampling

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory
variable {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NeZero n]

theorem joint_missing_meas : MeasurableSet {u : Space d × (Fin n → Space d) | u.1 ∉ hull u.2} := by
  simp_rw [missing_iff]
  exact measurableSet_lt measurable_const (gap_continuous (d:=d) (ι:=Fin n)).measurable

theorem missing_expectation :
    missingMass μ n = ∫ P, μ.real (hull P)ᶜ ∂iid μ n := by
  let A := {u : Space d × (Fin n → Space d) | u.1 ∉ hull u.2}
  have hm : MeasurableSet A := joint_missing_meas
  have hh : Integrable (A.indicator (fun _ => (1:ℝ))) (μ.prod (iid μ n)) :=
    (integrable_const (1:ℝ)).indicator hm
  have he := (integral_prod _ hh).symm.trans (integral_prod_symm _ hh)
  have hleft (x : Space d) : (∫ P, A.indicator (fun _ => (1:ℝ)) (x,P) ∂iid μ n) = missChance μ n x := by
    exact integral_indicator_one (missing_meas x)
  have hright (P : Fin n → Space d) : (∫ x, A.indicator (fun _ => (1:ℝ)) (x,P) ∂μ) = μ.real (hull P)ᶜ := by
    exact integral_indicator_one (hull_compact P).isClosed.measurableSet.compl
  simpa only [hleft,hright,missingMass] using he

theorem deletion_bound (x : Space d) :
    (n+1:ℝ) * (depth μ x * missChance μ n x) ≤ d+1 := by
  classical
  let B (i : Fin (n+1)) := {P : Fin (n+1) → Space d | gap x P < gap x (P ∘ i.succAbove)}
  let v (P : Fin n → Space d) := μ.real {z | gap x (Fin.cons z P) < gap x P}
  have hm (i : Fin (n+1)) : MeasurableSet (B i) := better_meas x i
  have joint : MeasurableSet {w : Space d × (Fin n → Space d) |
      gap x (Fin.cons w.1 w.2) < gap x w.2} := by
    apply measurableSet_lt _ ((gap_meas x).comp measurable_snd)
    apply (gap_meas x).comp; apply Measurable.of_eval
    intro j; refine Fin.cases ?_ (fun k => ?_) j
    · exact measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd
  have hv : Integrable v (iid μ n) := by
    apply (integrable_const (1:ℝ)).mono' (measurable_measure_prodMk_right (μ:=μ) joint).ennreal_toReal.aestronglyMeasurable
    filter_upwards with P
    change ‖v P‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ v P from measureReal_nonneg)]
    exact measureReal_le_one
  have hb (i : Fin (n+1)) : depth μ x * missChance μ n x ≤ (iid μ (n+1)).real (B i) := by
    rw [show (iid μ (n+1)).real (B i) = ∫ P, v P ∂iid μ n from deletion_probability μ x i]
    let A := {P : Fin n → Space d | x∉hull P}
    have ma : MeasurableSet A := missing_meas x
    have hh : ∫ P, A.indicator (fun _ => depth μ x) P ∂iid μ n = depth μ x * missChance μ n x := by
      rw [integral_indicator ma,setIntegral_const,smul_eq_mul,mul_comm]; rfl
    rw [←hh]
    apply integral_mono ((integrable_const _).indicator ma) hv
    intro P
    by_cases hP : P∈A
    · rw [Set.indicator_of_mem hP]; exact depth_le_chance μ x P hP
    · rw [Set.indicator_of_notMem hP]; exact measureReal_nonneg
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)
  have hi (i : Fin (n+1)) : Integrable ((B i).indicator (1 : (Fin (n+1) → Space d) → ℝ)) (iid μ (n+1)) :=
    (integrable_const (1:ℝ)).indicator (hm i)
  have he : ∑ i, (iid μ (n+1)).real (B i) ≤ (d:ℝ)+1 := by
    simp_rw [←integral_indicator_one (hm _)]
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    simpa using integral_mono (integrable_finsetSum _ (fun i _ => hi i))
      (integrable_const ((d:ℝ)+1)) (fun P => by
        simpa only [B,Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply,Finset.sum_boole,
          Nat.cast_add,Nat.cast_one] using
          (Nat.cast_le (α:=ℝ)).mpr (touches_deletion x P))
  simpa [nsmul_eq_mul] using hc.trans he

end WetHull
