module

public import SolvedProblems.TypeDRows
public import SolvedProblems.TypeDSeed
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace TypeDEulerian
open Polynomial
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem rank_four (q t : ℝ) : (rows q 2).map (sample t) =
    [seed0 q t, seed1 q t, seed2 q t, seed3 q t, seed4 q t, seed5 q t, seed6 q t, seed7 q t] := by
  simp only [rows,next,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil]
  simp only [List.cons.injEq, true_and,and_true]
  repeat' apply And.intro
  all_goals first | rfl | ext <;> norm_num [sample,cut,weight,splice,
    seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,derivative_mul,List.sum_cons,List.sum_nil] <;> ring

theorem all_ordered {q : ℝ} (hq : 0<q) (t : ℝ) (k : ℕ) :
    ((rows q (k+2)).map (sample t)).Pairwise (ordered t) := by
  induction k with
  | zero =>
    rw [rank_four]
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,
      forall_eq_or_imp,forall_eq, true_and,and_true]
    simp [seed_ordered_0_1 q t hq, seed_ordered_0_2 q t hq, seed_ordered_0_3 q t hq, seed_ordered_0_4 q t hq, seed_ordered_0_5 q t hq, seed_ordered_0_6 q t hq, seed_ordered_0_7 q t hq, seed_ordered_1_2 q t hq, seed_ordered_1_3 q t hq, seed_ordered_1_4 q t hq, seed_ordered_1_5 q t hq, seed_ordered_1_6 q t hq, seed_ordered_1_7 q t hq, seed_ordered_2_3 q t hq, seed_ordered_2_4 q t hq, seed_ordered_2_5 q t hq, seed_ordered_2_6 q t hq, seed_ordered_2_7 q t hq, seed_ordered_3_4 q t hq, seed_ordered_3_5 q t hq, seed_ordered_3_6 q t hq, seed_ordered_3_7 q t hq, seed_ordered_4_5 q t hq, seed_ordered_4_6 q t hq, seed_ordered_4_7 q t hq, seed_ordered_5_6 q t hq, seed_ordered_5_7 q t hq, seed_ordered_6_7 q t hq]
  | succ k ih => exact next_ordered hq ih _

end
end TypeDEulerian
