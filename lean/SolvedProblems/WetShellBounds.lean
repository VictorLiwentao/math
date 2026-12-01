module
public import SolvedProblems.WetShellMixture
public import SolvedProblems.WetHullBlock
@[expose] public section
noncomputable section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology InnerProductSpace
theorem main_lower (A : Set Plane) (k : ℕ) : a k*(mainLaw k).real A≤law.real A := by
  rw [law_real]
  exact (le_add_of_nonneg_right (mul_nonneg (a_pos _).le measureReal_nonneg)).trans
    ((val_summable A).le_tsum k fun j _ => val_nn A j)
theorem budget {A : Set Plane} (k : ℕ) (early : ∀ j<k,(mainLaw j).real A=0 ∧ (bridgeLaw j).real A=0)
    (own : (mainLaw k).real A≤weight (k+1)/weight k) : law.real A≤6*a (k+1) := by
  have cut := (val_summable A).sum_add_tsum_nat_add (k+1)
  have first : ∑ i ∈range (k+1),val A i=val A k := by
    rw [sum_range_succ,show ∑ i ∈range k,val A i=0 from sum_eq_zero (fun i hi => by simp [val,(early i (mem_range.mp hi)).1,(early i (mem_range.mp hi)).2]),zero_add]
  have valK : val A k≤2*a (k+1) := by
    have pay := mul_le_mul_of_nonneg_left own (a_pos k).le
    have cancel : a k*(weight (k+1)/weight k)=a (k+1) := by unfold a;field_simp [(weight_pos k).ne']
    rw [cancel] at pay
    unfold val;linarith [mul_le_of_le_one_right (a_pos (k+1)).le (measureReal_le_one (μ:=bridgeLaw k) (s:=A))]
  have tail1 : Summable (fun i : ℕ => a (i+(k+1))) := (summable_nat_add_iff _).mpr a_sums
  have tail2 : Summable (fun i : ℕ => a ((i+(k+1))+1)) := (summable_nat_add_iff _).mpr a_next_sums
  have tail := Summable.tsum_le_tsum (fun i => val_le A (i+(k+1))) ((summable_nat_add_iff _).mpr (val_summable A)) (tail1.add tail2)
  rw [Summable.tsum_add tail1 tail2] at tail
  have tail2le : (∑' n : ℕ,a ((n+(k+1))+1)) ≤ 2*a (k+2) := by simpa only [Nat.add_assoc] using a_tail (k+2)
  have step : a (k+2) ≤ a (k+1) := div_le_div_of_nonneg_right (by linarith [weight_halving (k+1),weight_pos (k+1)]) Zpos.le
  rw [law_real,←cut,first]; linarith [a_tail (k+1)]
theorem own_half (k : ℕ) {x : Plane} (hx : radius k≤‖x‖) : law.real (half x x)≤6*a (k+1) := by
  apply budget k _ (main_cap k hx)
  intro j lt
  exact ⟨close_misses ((main_ae j).mono fun _ h => h.2) ((main_before lt).trans_le hx),
    close_misses (bridge_ae j) ((bridge_before lt).trans_le hx)⟩
theorem tail_ball (k : ℕ) : law.real {x : Plane | radius k+h k<‖x‖}≤6*a (k+1) := by
  have vanish {μ : Measure Plane} (hm : ∀ᵐ x ∂μ,‖x‖≤radius k+h k) : μ.real {x : Plane | radius k+h k<‖x‖}=0 := by
    have hh : μ {x : Plane | radius k+h k<‖x‖}=0 := by simpa only [ae_iff,not_le] using hm
    simp [measureReal_def,hh]
  apply budget k
  · intro j lt
    exact ⟨vanish ((main_ae j).mono fun _ hz => by linarith [hz.2,main_before lt,hpos k]),
      vanish ((bridge_ae j).mono fun _ hz => by linarith [bridge_before lt,hpos k])⟩
  · rw [vanish ((main_ae k).mono fun _ h => h.2)];exact div_nonneg (weight_pos _).le (weight_pos _).le
theorem wet_bound : ∃ b>0,∀ (k : ℕ) (t : ℝ),t<b*a (k+1) → wetMass law t≤6*a (k+1) := by
  obtain ⟨b,bp,cap⟩ := inner_halfspace
  refine ⟨b,bp,fun k t ht => (measureReal_mono ?_).trans (tail_ball k)⟩
  intro x shallow
  change depth law x≤t at shallow
  change radius k+h k < ‖x‖
  by_contra! small
  have hRay : ∀ᵐ (r : Ray) ∂(mainWindow (k+1)).rayMeasure,2*(radius k+h k)≤(r:ℝ) := by
    filter_upwards [mainRay (k+1)] with r hr
    have rr:=hr.1;rw [radius_next] at rr;linarith [radius_four k,htiny k]
  have d : b*a (k+1)≤depth law x := by
    apply le_ciInf
    intro u
    have q := cap (mainWindow (k+1)).rayMeasure (radius k+h k) hRay x u small
    exact ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left q (a_pos _).le)).trans (main_lower (half x u) (k+1))
  linarith

theorem miss_lower_half {μ : Measure Plane} [IsProbabilityMeasure μ] (x : Plane) (n : ℕ) :
    (1-μ.real (half x x))^n ≤ missChance μ n x := by
  let A := (half x x)ᶜ
  have sub : Set.univ.pi (fun _ : Fin n => A) ⊆ {P | x∉hull P} := by
    intro P hP hx
    have hconv : Convex ℝ {z : Plane | ⟪x,z⟫_ℝ<⟪x,x⟫_ℝ} := convex_halfSpace_lt (innerSL ℝ x).toLinearMap.isLinear _
    have sub' : range P ⊆ {z : Plane | ⟪x,z⟫_ℝ<⟪x,x⟫_ℝ} := by
      rintro _ ⟨i,rfl⟩
      have q := hP i (Set.mem_univ i)
      change ¬0≤⟪x,P i-x⟫_ℝ at q;rw [inner_sub_right] at q
      change ⟪x,P i⟫_ℝ<⟪x,x⟫_ℝ
      linarith
    exact lt_irrefl ⟪x,x⟫_ℝ ((convexHull_min sub' hconv) hx)
  refine Eq.trans_le ?_ (measureReal_mono (μ:=iid μ n) sub)
  rw [←probReal_compl_eq_one_sub (half_meas _ _)]
  change (μ A).toReal^n = ((Measure.pi (fun _ : Fin n => μ)) _).toReal
  rw [Measure.pi_pi];simp

theorem miss_integrable (n : ℕ) [NeZero n] : Integrable (missChance law n) law := by
  have hm : Measurable (missChance law n) := (measurable_measure_prodMk_left (joint_missing_meas (d:=2) (n:=n)) (ν:=iid law n)).ennreal_toReal
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤missChance law n x from measureReal_nonneg)]; exact measureReal_le_one)

theorem shell_miss (k n : ℕ) [NeZero n] (small : 6*a (k+1)≤1/2) :
    a k * Real.exp (-2*(6*a (k+1))*n) ≤ missingMass law n := by
  have sub : ENNReal.ofReal (a k) • mainLaw k≤law :=
    (le_add_of_nonneg_right (show 0 ≤ ENNReal.ofReal (a (k+1)) • bridgeLaw k from bot_le)).trans (Measure.le_sum term k)
  have hi := miss_integrable n
  have hpri := integral_mono_measure sub (show 0≤ᵐ[law] missChance law n from ae_of_all _ fun _ => measureReal_nonneg) hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal (a_pos k).le,smul_eq_mul] at hpri
  apply le_trans _ hpri
  apply mul_le_mul_of_nonneg_left _ (a_pos _).le
  have mi : Integrable (missChance law n) (mainLaw k) := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (a_pos k)) ENNReal.ofReal_ne_top).mp (hi.mono_measure sub)
  rw [show Real.exp (-2*(6*a (k+1))*n)=(∫ _ : Plane,Real.exp (-2*(6*a (k+1))*n) ∂mainLaw k) by simp]
  apply integral_mono_ae (integrable_const _) mi
  filter_upwards [main_ae k] with x hx
  exact (survival_exp (mul_nonneg (by norm_num) (a_pos _).le) small n).trans ((pow_le_pow_left₀ (by linarith) (by linarith [own_half k hx.1]) n).trans (miss_lower_half x n))
end WetHull.Shell
