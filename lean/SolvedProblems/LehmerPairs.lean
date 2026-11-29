module

public import SolvedProblems.LehmerAverages
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Lehmer
open Finset

def pairShape {n} (p : Code 2) (a b : Fin n) :=
  ∀ i j : Fin 2, decode p i < decode p j ↔ ![a,b] i < ![a,b] j

instance {n} (p : Code 2) (a b : Fin n) : Decidable (pairShape p a b) := by
  unfold pairShape; infer_instance

def pairVal {n} (p : Code 2) (c : Code n) (i j : Fin n) : ℕ :=
  if i<j ∧ pairShape p (decode c i) (decode c j) then 1 else 0

def headPair {n} (p : Code 2) (d : Fin (n+1)) : ℕ :=
  ∑ x : Fin n, if pairShape p d (d.succAbove x) then 1 else 0

theorem pair_sum {n} (p : Code 2) (c : Code n) :
    occurrences p 0 c = ∑ i : Fin n, ∑ j : Fin n, pairVal p c i j := by
  unfold occurrences
  rw [card_filter,← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm (fun J => if occurrence p 0 c J then 1 else 0),
      Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change (if occurrence p 0 c ![a,b] then 1 else 0) = _
  have increasing : (∀ i j : Fin 2, i<j → ![a,b] i < ![a,b] j) ↔ a<b := by
    constructor
    · intro h; exact h 0 1 (by decide)
    · intro lt i j; fin_cases i <;> fin_cases j <;> simp [lt]
  have pick (i : Fin 2) : decode c (![a,b] i) = ![decode c a,decode c b] i := by fin_cases i <;> rfl
  simp only [occurrence,pairVal,bonds,Nat.zero_testBit,Bool.false_eq_true,false_implies,implies_true,and_true,
    true_and,increasing,pick,pairShape]
  split <;> simp_all

theorem omit_invariance {n} (p : Code 2) (d : Fin (n+1)) (a b : Fin n) :
    pairShape p (d.succAbove a) (d.succAbove b) ↔ pairShape p a b := by
  have pick (i : Fin 2) : ![d.succAbove a,d.succAbove b] i = d.succAbove (![a,b] i) := by
    fin_cases i <;> rfl
  simp only [pairShape,pick,(Fin.strictMono_succAbove d).lt_iff_lt]

theorem pair_step {n} (p : Code 2) (c : Code (n+1)) :
    occurrences p 0 c = headPair p c.1 + occurrences p 0 c.2 := by
  rw [pair_sum,pair_sum,Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [pairVal,lt_irrefl,false_and,ite_false,zero_add,Fin.succ_pos,true_and,decode,Fin.cases_zero,Fin.cases_succ]
    exact Equiv.sum_comp (permutation c.2) (fun i => if pairShape p c.1 (c.1.succAbove i) then 1 else 0)
  · apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [pairVal,Fin.not_lt_zero,false_and,ite_false,zero_add,Fin.succ_lt_succ_iff,decode,Fin.cases_succ,omit_invariance]

theorem classical_pairs (p : Code 2) : homomesic (k := 2) p 0 := by
  intro n a b
  exact additive_stat (fun _ c => occurrences p 0 c) (fun _ d => headPair p d) (fun _ c => pair_step p c) n a b

end Lehmer
