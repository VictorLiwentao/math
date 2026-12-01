module

public import SolvedProblems.WetHullLayers

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory Real
variable {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem missChance_integrable (n : ℕ) : Integrable (missChance μ n) μ := by
  cases n with
  | zero =>
    have eq : missChance μ 0 = fun _ => 1 := by funext x; simp [missChance,hull]
    rw [eq]; exact integrable_const _
  | succ n =>
    apply (integrable_const (1:ℝ)).mono' (measurable_measure_prodMk_left (ν:=iid μ (n+1)) joint_missing_meas).ennreal_toReal.aestronglyMeasurable
    filter_upwards with x
    change ‖missChance μ (n+1) x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤missChance μ (n+1) x from measureReal_nonneg)]
    exact measureReal_le_one

theorem record_good (q : ℝ) {j n : ℕ} (hrec : record (recordValue (fun k => wetMass μ (dyadic k)) q) (j+1))
    (lower : 2^j ≤ n) (upper : n ≤ 2^(j+1)) :
    missingMass μ n ≤ (1+∑' l, layer (rate d) q l)*wetMass μ (1/n) := by
  classical
  let A (k) := {x : Space d | depth μ x≤dyadic k}
  let W (k) := wetMass μ (dyadic k)
  let b := rate d
  have hb : 0<b := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let f (l : ℕ) := 2*exp (-(b/2)*(2:ℝ)^l)
  have pos (l) : 0≤f l := by dsimp [f]; positivity
  have meas (k) : MeasurableSet (A k) := measurableSet_le (depth_upper μ).measurable measurable_const
  have integr (k) (v : ℝ) : Integrable ((A k).indicator (fun _ => v)) μ := (integrable_const v).indicator (meas k)
  have point (x : Space d) : missChance μ n x ≤ (A (j+1)).indicator (fun _ => (1:ℝ)) x +
        ∑ l∈range (j+1), (A (j-l)).indicator (fun _ => f l) x := by
    have nn (l) : 0 ≤ (A (j-l)).indicator (fun _ => f l) x := Set.indicator_nonneg (fun _ _ => pos l) _
    by_cases good : x∈A (j+1)
    · rw [Set.indicator_of_mem good]
      exact (show missChance μ n x≤1 from measureReal_le_one).trans (le_add_of_nonneg_right (sum_nonneg fun l _ => nn l))
    · rw [Set.indicator_of_notMem good,zero_add]
      obtain ⟨l,hl,hd,hd'⟩ := depth_interval (depth_bounds μ x).2 (lt_of_not_ge good)
      have h := sample_times_depth hl lower hd
      have test := depth_exponential μ n x
      have expLe : missChance μ n x ≤ f l := test.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          change -b*n*depth μ x ≤ -(b/2)*2^l
          nlinarith only [mul_le_mul_of_nonneg_left h hb.le])) zero_le_two)
      have bound := Finset.single_le_sum (s:=range (j+1)) (fun k _ => nn k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      rw [Set.indicator_of_mem (show x∈A (j-l) from hd')] at bound
      exact expLe.trans bound
  have h := integral_mono (missChance_integrable μ n) ((integr _ 1).add (integrable_finsetSum _ fun l _ => integr _ (f l))) point
  have ev (k) (v : ℝ) : ∫ x, (A k).indicator (fun _ => v) x ∂μ = v*W k := by
    rw [integral_indicator (meas k),setIntegral_const,smul_eq_mul,mul_comm]; rfl
  change missingMass μ n ≤ ∫ x, (A (j+1)).indicator (fun _ => (1:ℝ)) x + ∑ l∈range (j+1), (A (j-l)).indicator (fun _ => f l) x ∂μ at h
  rw [integral_add (integr _ 1) (integrable_finsetSum _ fun l _ => integr _ (f l)),integral_finsetSum _ (fun l _ => integr _ (f l))] at h
  simp only [ev,one_mul] at h
  have sumle : ∑ l∈range (j+1), f l * W (j-l) ≤ ∑ l∈range (j+1), layer b q l*W (j+1) := by
    apply sum_le_sum
    intro l hl
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have posw (k) : 0<W k := lt_of_lt_of_le (by dsimp [dyadic]; positivity) (dyadic_lower μ k)
    have growth := dyadic_record_growth W posw (k:=j-l) (j:=j+1) (by omega) hrec
    rw [show j+1-(j-l) = l+1 by omega,Real.rpow_mul_natCast (by norm_num)] at growth
    have Z := mul_le_mul_of_nonneg_left growth (pos l)
    simpa only [layer,f,mul_assoc] using Z
  have total := (layer_summable hb q).sum_le_tsum (range (j+1)) (fun l _ => by dsimp [layer]; positivity)
  have scale : W (j+1) ≤ wetMass μ (1/n) := by
    have hn : 0<n := lt_of_lt_of_le (pow_pos (by decide) j) lower
    have un : (n:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast upper
    have ht : dyadic (j+1) ≤ 1/(n:ℝ) := by rw [one_div]; exact inv_anti₀ (by positivity) un
    exact measureReal_mono (fun x hx => le_trans hx ht)
  have tsum_pos : 0 ≤ ∑' l, layer b q l := tsum_nonneg (fun l => by dsimp [layer]; positivity)
  calc
    _ ≤ W (j+1)+∑ l∈range (j+1), layer b q l*W (j+1) := h.trans (add_le_add le_rfl sumle)
    _ ≤ (1+∑' l, layer b q l)*W (j+1) := by
      rw [←sum_mul,add_mul,one_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total measureReal_nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)

end WetHull
