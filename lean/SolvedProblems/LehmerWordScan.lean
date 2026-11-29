module

public import SolvedProblems.LehmerFiniteSums
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Lehmer

/-- The explicit one-line words in a rotation period, in time order. -/
def orbitWords {n} (c : Code n) : List (List ℕ) :=
  List.ofFn fun i : Fin (period n) => List.ofFn fun j => (decode (rotate i c) j).val

def wordPair {n : ℕ} (p : Code 2) (m : ℕ) (w : List ℕ) : ℕ :=
  visit n fun i => visit n fun j =>
    if i<j ∧ pairBonds m i j ∧ rel (decode p 0) (decode p 1) w[i.val]! w[j.val]! then 1 else 0

def wordTriple {n : ℕ} (p : Code 3) (m : ℕ) (w : List ℕ) : ℕ :=
  visit n fun i => visit n fun j => if i<j then visit n fun k =>
    if j<k ∧ tripleBonds m i j k ∧ (rel (decode p 0) (decode p 1) w[i.val]! w[j.val]! &&
      rel (decode p 0) (decode p 2) w[i.val]! w[k.val]! &&
      rel (decode p 1) (decode p 2) w[j.val]! w[k.val]!) then 1 else 0
    else 0

theorem at_literal {n} (w : Fin n → ℕ) (i : Fin n) : (List.ofFn w)[i.val]! = (w i) := by
  have h : i.val<(List.ofFn w).length := by simpa using i.isLt
  simp [h]

theorem score_on_words_pair {n} (p : Code 2) (m : ℕ) (c : Code n) :
    score p m c = ((orbitWords c).map (wordPair (n := n) p m)).sum := by
  rw [score_pair]
  unfold orbitWords orbitScan
  rw [List.map_ofFn,List.sum_ofFn,←sum_visit]
  congr 1; funext i
  simp only [Function.comp_apply,scan2,wordPair,at_literal]

theorem score_on_words_triple {n} (p : Code 3) (m : ℕ) (c : Code n) :
    score p m c = ((orbitWords c).map (wordTriple (n := n) p m)).sum := by
  rw [score_triple]
  unfold orbitWords orbitScan
  rw [List.map_ofFn,List.sum_ofFn,←sum_visit]
  congr 1; funext i
  simp only [Function.comp_apply,scan3,wordTriple,at_literal]

end Lehmer
