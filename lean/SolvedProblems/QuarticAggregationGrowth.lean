module
public import SolvedProblems.QuarticAggregationEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
noncomputable section
namespace QuarticAggregation
open Real Filter MeasureTheory
open scoped Topology
theorem raw_growth {b : ℝ} (bl : b<4) :
    ∃ M : ℝ,1≤M ∧ ∀ r : ℝ, M≤r → r^4/8≤raw b r := by
  by_cases bp : 0<b
  · have e : 0<4-b := sub_pos.mpr bl
    have lim := tendsto_rpow_neg_atTop e
    have small := lim.eventually_lt_const (show 0<b/8 by linarith)
    obtain ⟨T,ht⟩ := eventually_atTop.mp small
    refine ⟨max 1 T,le_max_left ..,?_⟩
    intro r hr
    have rp := zero_lt_one.trans_le ((le_max_left ..).trans hr)
    have h := ht r ((le_max_right ..).trans hr)
    have diff : r^b=r^(-(4-b))*r^4 := by
      rw [←rpow_natCast r 4,←rpow_add rp]
      congr 1
      norm_num
    have p : 0≤r^4 := by positivity
    rw [raw,if_neg bp.ne',diff]
    have u := mul_le_mul_of_nonneg_right h.le p
    apply sub_nonneg.mp
    field_simp
    nlinarith
  by_cases bz : b=0
  · subst b
    refine ⟨2,by norm_num,?_⟩
    intro r hr
    have rp : 0<r := by linarith
    have l := log_le_sub_one_of_pos rp
    have pow : r^3≥2^3 := pow_le_pow_left₀ (by norm_num) hr _
    have h := mul_le_mul_of_nonneg_right pow rp.le
    simp [raw]
    nlinarith only [l,h]
  · refine ⟨1,le_rfl,?_⟩
    intro r hr
    have rp := zero_lt_one.trans_le hr
    have n := div_nonpos_of_nonneg_of_nonpos (rpow_nonneg rp.le b) (le_of_not_gt bp)
    rw [raw,if_neg bz]
    nlinarith [show 0≤r^4 by positivity]
theorem cost_coercive {b : ℝ} (bl : b<4) : ∃ C : ℝ,∀ r : ℝ,0≤r →
    r^4≤C+8*(cost b r).toReal := by
  obtain ⟨M,mp,large⟩ := raw_growth bl
  refine ⟨max (M^4) (8*raw b 1),?_⟩
  intro r rn
  by_cases mr : M≤r
  · have reg : r≠0 := (zero_lt_one.trans_le (mp.trans mr)).ne'
    rw [cost_real_eq bl rn (.inl reg)]
    linarith [large r mr,le_max_right (M^4) (8*raw b 1)]
  · exact (pow_le_pow_left₀ rn (le_of_not_ge mr) 4).trans
      ((le_max_left ..).trans (le_add_of_nonneg_right (by positivity)))
end QuarticAggregation
