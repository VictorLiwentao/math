module

public import SolvedProblems.WetHullGoodBlock
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset MeasureTheory Real Filter intervalIntegral
open scoped Topology

def harmonicCount (S : Set ℕ) (N : ℕ) := ∑ n∈Finset.Icc 1 N, S.indicator (fun k : ℕ => (k:ℝ)⁻¹) n
def lowerLogDensity (S : Set ℕ) := liminf (fun N : ℕ => harmonicCount S N / Real.log N) atTop

theorem block_weight (j : ℕ) :
    Real.log 2 ≤ ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), (k:ℝ)⁻¹ := by
  have hlt : 0<(2^j:ℕ) := by positivity
  have h := (inv_antitoneOn_Icc_right (show (0:ℝ)<(2^j:ℕ) by positivity)).integral_le_sum_Ico
    (show (2^j:ℕ)≤2^(j+1) by rw [pow_succ]; omega)
  rw [integral_inv_of_pos (by positivity) (by positivity)] at h
  convert h using 2
  push_cast; field_simp; ring

theorem logarithmic_blocks (S : Set ℕ) (rec : ℕ → Prop) [DecidablePred rec]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (count : ∀ j, ρ*j ≤ (((Finset.range j).filter rec).card : ℝ))
    (hs : ∀ j, rec j → ∀ n, 2^j≤n → n < 2^(j+1) → n∈S) :
    ρ ≤ lowerLogDensity S := by
  let f := S.indicator (fun k : ℕ => (k:ℝ)⁻¹)
  have nn (k) : 0≤f k := Set.indicator_nonneg (fun i _ => by positivity) _
  have block (j : ℕ) : (if rec j then Real.log 2 else 0) ≤ ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), f k := by
    split_ifs with hr
    · have eq : ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), f k = ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), (k:ℝ)⁻¹ := by
        apply sum_congr rfl; intro k hk
        exact Set.indicator_of_mem (hs j hr k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2) _
      rw [eq]; exact block_weight j
    · exact sum_nonneg (fun k _ => nn k)
  have throughBlocks (j : ℕ) : (((Finset.range j).filter rec).card:ℝ)*Real.log 2 ≤ ∑ k∈Finset.Ico 1 (2^j : ℕ), f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := add_le_add ih (block j)
      rw [Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ]; omega)] at h
      by_cases hr : rec j <;> simpa [Finset.range_add_one,filter_insert,hr,add_mul] using h
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have low (N : ℕ) (hN : 2 ≤ N) :
      ρ - (ρ*Real.log 2)/Real.log N ≤ harmonicCount S N / Real.log N := by
    let j := Nat.log 2 N
    have hn : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have htop : N < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hlog := Real.log_le_log (by positivity : 0<(N:ℝ)) (show (N:ℝ)≤(2:ℝ)^(j+1) by exact_mod_cast htop.le)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hcomp : ∑ k∈Finset.Ico 1 (2^j : ℕ), f k ≤ harmonicCount S N := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le.trans (Nat.pow_log_le_self 2 (by omega))⟩
      · exact fun k _ _ => nn k
    have H := (mul_le_mul_of_nonneg_right (count j) logpos.le).trans ((throughBlocks j).trans hcomp)
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [H,mul_le_mul_of_nonneg_left hlog hρ]
  have upper : ∀ᶠ N : ℕ in atTop, harmonicCount S N/Real.log N ≤ 1+1/Real.log 2 := by
    filter_upwards [eventually_ge_atTop 2] with N hn
    have posN : (0:ℝ)<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have H : harmonicCount S N ≤ ∑ k∈Finset.Icc 1 N, (k:ℝ)⁻¹ := by
      apply sum_le_sum; intro k _
      exact Set.indicator_le_self' (fun n _ => by positivity) k
    have lg := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ)≤N)
    calc
      _ ≤ (1+Real.log N)/Real.log N := div_le_div_of_nonneg_right (H.trans h) posN.le
      _ = 1+1/Real.log N := by rw [add_div,div_self posN.ne',add_comm]
      _ ≤ _ := add_le_add le_rfl (one_div_le_one_div_of_le logpos lg)
  have hbound : atTop.IsCoboundedUnder (· ≥ ·) (fun N : ℕ => harmonicCount S N/Real.log N) :=
    (isBoundedUnder_of_eventually_le upper).isCoboundedUnder_ge
  apply le_of_forall_lt
  intro r hr
  obtain ⟨s,hrs,hsρ⟩ := exists_between hr
  apply hrs.trans_le
  have lim : Tendsto (fun N : ℕ => ρ-(ρ*Real.log 2)/Real.log N) atTop (𝓝 ρ) := by
    simpa only [sub_zero,Function.comp_def] using! tendsto_const_nhds.sub ((tendsto_const_nhds (x:=ρ*Real.log 2)).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  apply le_liminf_of_le hbound
  filter_upwards [lim.eventually_const_lt hsρ,eventually_ge_atTop 2] with N h hn
  exact h.le.trans (low N hn)

theorem logarithmic_wet_part (d : ℕ) (q : ℝ) (hq : 1<q) :
    ∃ C : ℝ, 0<C ∧ ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      1-1/q ≤ lowerLogDensity {n : ℕ | 0<n ∧ (∫ P, μ.real (hull P)ᶜ ∂iid μ n) ≤ C*wetMass μ (1/n)} := by
  let C := 1+∑' l, layer (rate d) q l
  have nn : 0 ≤ ∑' l, layer (rate d) q l := tsum_nonneg (fun l => by dsimp [layer]; positivity)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro μ _ _
  let w := fun k => wetMass μ (dyadic k)
  apply logarithmic_blocks _ (fun k => record (recordValue w q) (k+1))
    (by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr hq.le)
    (dyadic_record_count hq w (wet_one μ) (wet_antitone μ) (dyadic_lower μ))
  intro j hrec n hn hu
  have hn' : 0<n := lt_of_lt_of_le (by positivity) hn
  haveI : NeZero n := ⟨hn'.ne'⟩
  exact ⟨hn',by rw [←missing_expectation μ]; exact record_good μ q hrec hn hu.le⟩

end WetHull
