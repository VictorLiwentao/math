module

public import SolvedProblems.DirectionalQuantileHullControl

@[expose] public section
noncomputable section
namespace DirectionalQuantileHull
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

private lemma cdf_limit (c : ℝ) :
    Tendsto (fun n : ℕ => (1-c/n)^n) atTop (𝓝 (Real.exp (-c))) := by
  simpa only [neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-c)

private lemma choose_tails (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      M*((1-Real.exp (-a))+Real.exp (-b)) < ε := by
  have invLim : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have large := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := Real.continuous_exp.continuousAt.tendsto.comp invLim.neg
  have bound := (((tendsto_const_nhds (x:=(1:ℝ))).sub small).add large).const_mul (M:ℝ)
  have bound' : Tendsto (fun k : ℕ => (M:ℝ)*((1-Real.exp (-(1/(k:ℝ))))+Real.exp (-(k:ℝ))))
      atTop (𝓝 0) := by simpa [Function.comp_def] using bound
  obtain ⟨k,hk,hlim⟩ := ((eventually_gt_atTop 1).and
    (bound'.eventually_lt tendsto_const_nhds hε)).exists
  have hk' : (1:ℝ)<k := by exact_mod_cast hk
  have kp := zero_lt_one.trans hk'
  exact ⟨1/k,k,one_div_pos.mpr kp,(div_lt_one kp).mpr hk',hk',hlim⟩

/-- Uniform relative concentration of every fixed pair of directional quantiles
implies simultaneous two-sided containment of the entire sample hull. -/
theorem quantile_ratio_sufficient {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsNegInvariant] (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p)
    (ratio : ∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |q u (a/n) / q u (b/n) - 1| < ε) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody q n) δ n)) atTop (𝓝 1) := by
  intro δ hδ hδ'
  obtain ⟨M,tests⟩ := uniform_test_bound d δ hδ hδ'
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a,b,ha,ha',hb,chosen⟩ := choose_tails M ε hε
  have hdn : 0 < δ/2 := by positivity
  have r1 := ratio a 1 ha ha' (δ/2) hdn
  have r2 := ratio 1 b zero_lt_one hb (δ/2) hdn
  have limits := (((tendsto_const_nhds (x:=(1:ℝ))).sub (cdf_limit a)).add (cdf_limit b)).const_mul (M:ℝ)
  have err : ∀ᶠ n : ℕ in atTop, (M:ℝ)*((1-(1-a/n)^n)+(1-b/n)^n) < ε :=
    limits.eventually_lt tendsto_const_nhds chosen
  have big : ∀ᶠ n : ℕ in atTop, b < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)
  filter_upwards [big,err,r1,r2,eventually_positive_quantiles μ q quant] with n hn herr rlo rhi pos
  have npos : (0:ℝ) < n := by linarith
  have nh : 0 < n := by exact_mod_cast npos
  have bpos : 0 < b := by linarith
  have pa := div_pos ha npos
  have pa' := (div_lt_one npos).mpr (by linarith : a < n)
  have pb := div_pos bpos npos
  have pb' := (div_lt_one npos).mpr hn
  have hn' := (div_lt_one npos).mpr (by linarith : (1:ℝ)<n)
  have sym := quantile_opposite μ q quant (one_div_pos.mpr npos) hn'
  obtain ⟨T,hT,control⟩ := tests q n nh pos sym
  let G := success (quantileBody q n) δ n
  have good (x : Fin n → Space d)
      (h : ∀ u ∈ T, x ∈ allBelow u (q u (a/n)) ∧ x ∉ allBelow u (q u (b/n))) : x ∈ G := by
    apply control x
    intro u hu
    have rel₁ := abs_lt.mp (rlo u)
    have rel₂ := abs_lt.mp (rhi u)
    have tpos := zero_lt_one.trans_le (pos u)
    have upper : q u (a/n) ≤ (1+δ/2)*q u (1/n) :=
      (div_le_iff₀ tpos).mp (by linarith only [rel₁.2])
    have rb : 0 < q u (1/n) / q u (b/n) := by linarith only [rel₂.1,hδ']
    have qbpos : 0 < q u (b/n) := by
      by_contra! hnq
      exact rb.not_ge (div_nonpos_of_nonneg_of_nonpos tpos.le hnq)
    have rel := (div_lt_iff₀ qbpos).mp (by linarith only [rel₂.2] : q u (1/n)/q u (b/n) < 1+δ/2)
    have lower : (1-δ/2)*q u (1/n) ≤ q u (b/n) := by
      have b₁ := mul_le_mul_of_nonneg_left rel.le (show 0≤1-δ/2 by linarith)
      have b₂ := mul_nonneg (sq_nonneg (δ/2)) qbpos.le
      nlinarith only [b₁,b₂]
    obtain ⟨hi,lo⟩ := h u hu
    rw [allBelow_iff] at hi lo
    push Not at lo
    obtain ⟨j,hj⟩ := lo
    exact ⟨fun j => (hi j).trans upper,⟨j,lower.trans hj.le⟩⟩
  have lower := finite_test_prob μ G T (fun u => q u (a/n)) (fun u => q u (b/n))
    (1-a/n) (1-b/n) (fun u => quant u _ pa pa') (fun u => quant u _ pb pb') good
  have one : (iid μ n).real G ≤ 1 := by simp
  have small : (1-a/n)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have plus : 0 ≤ (1-b/n)^n := pow_nonneg (by linarith) _
  have m := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ M by exact_mod_cast hT)
    (show 0 ≤ (1-(1-a/n)^n)+(1-b/n)^n by linarith)
  change dist ((iid μ n).real G) 1 < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr one)]
  linarith

/-- The complete equivalence for symmetric, absolutely continuous Euclidean
probability laws of full support. In particular this includes every
origin-symmetric law with continuous positive density in the manuscript. -/
theorem quantile_hull_iff {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsNegInvariant] (ac : μ ≪ volume) (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p) :
    (∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto
      (fun n => (iid μ n).real (success (quantileBody q n) δ n)) atTop (𝓝 1)) ↔
    (∀ a b : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u, |q u (a/n) / q u (b/n) - 1| < ε) :=
  ⟨quantile_ratio_necessary μ ac q quant,quantile_ratio_sufficient μ q quant⟩

end DirectionalQuantileHull
