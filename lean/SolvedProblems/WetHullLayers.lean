module

public import SolvedProblems.WetHullProjection
public import SolvedProblems.WetHullRecords
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory Real Filter
open scoped Topology
variable {d : ℕ}

def rate (d : ℕ) : ℝ := Real.log 2/(2*((d:ℝ)+1)+1)
def layer (b q : ℝ) (l : ℕ) : ℝ := 2 * exp (-(b/2)*(2:ℝ)^l) * ((2:ℝ)^q)^(l+1)

theorem layer_summable {b : ℝ} (hb : 0<b) (q : ℝ) : Summable (layer b q) := by
  let C := (2:ℝ)^q
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hex : Tendsto (fun l : ℕ => exp (-(b/2)*(2:ℝ)^l)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_const_nhds.neg_mul_atTop (by linarith : -(b/2)<0) hpow
  have hlim : Tendsto (fun l : ℕ => C*exp (-(b/2)*(2:ℝ)^l)) atTop (𝓝 0) := by simpa using hex.const_mul C
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with l hl
  have pos (j) : 0 ≤ layer b q j := by dsimp [layer]; positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg (pos _)]
  have he : layer b q (l+1) = C*exp (-(b/2)*(2:ℝ)^l)*layer b q l := by
    dsimp [C,layer]
    rw [pow_succ (2:ℝ) l,show -(b/2)*(2^l*2)=-(b/2)*2^l+(-(b/2)*2^l) by ring,Real.exp_add,pow_succ _ (l+1)]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hl.le (pos l)

theorem wet_antitone (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    Antitone (fun j => wetMass μ (dyadic j)) := by
  intro j k hjk
  have h' : dyadic k ≤ dyadic j := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjk)
  exact measureReal_mono (fun x hx => le_trans hx h')

theorem wet_one (μ : Measure (Space d)) [IsProbabilityMeasure μ] : wetMass μ (dyadic 0)=1 := by
  have h : {x | depth μ x≤dyadic 0} = univ := Set.eq_univ_of_forall fun x => by simpa [dyadic] using (depth_bounds μ x).2
  simp [wetMass,h]

theorem dyadic_lower (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NullSingletonClass μ] (j : ℕ) :
    dyadic j ≤ wetMass μ (dyadic j) := by
  cases j with
  | zero => rw [wet_one]; simp [dyadic]
  | succ j =>
    apply wet_lower μ _ (by dsimp [dyadic]; positivity)
    dsimp [dyadic]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))

theorem depth_interval {δ : ℝ} (hδ : δ≤1) {j : ℕ} (hm : dyadic (j+1)<δ) :
    ∃ l≤j, dyadic ((j-l)+1)<δ ∧ δ≤dyadic (j-l) := by
  classical
  have ex : ∃ n, dyadic n<δ := ⟨j+1,hm⟩
  let n := Nat.find ex
  have hn : dyadic n<δ := Nat.find_spec ex
  have lo : 0<n := by by_contra! h; have E : n=0 := Nat.eq_zero_of_le_zero h; simp [E,dyadic] at hn; linarith
  have hi : n≤j+1 := Nat.find_min' ex hm
  have prev : δ≤dyadic (n-1) := not_lt.mp (Nat.find_min ex (show n-1<n by omega))
  refine ⟨j-(n-1),by omega,?_⟩
  rw [show j-(j-(n-1))=n-1 by omega,show n-1+1=n by omega]
  exact ⟨hn,prev⟩

theorem sample_times_depth {j l n : ℕ} (hl : l≤j) (hn : 2^j≤n) {δ : ℝ} (hd : dyadic ((j-l)+1)<δ) :
    (2:ℝ)^l/2 ≤ n*δ := by
  have h : (2:ℝ)^j ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < dyadic ((j-l)+1) := by dsimp [dyadic]; positivity
  apply le_trans _ (mul_le_mul h hd.le pos.le (by positivity))
  rw [dyadic,pow_succ,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  have eq : (2:ℝ)^l * 2^(j-l) = 2^j := by rw [←pow_add]; congr 1; omega
  linarith

end WetHull
