module

public import SolvedProblems.ParkingValues

@[expose] public section
namespace Parking
open Finset
theorem table_step {s a b : ℕ} (hs : s<17) (hab : a≤b) (hb : b≤s+1) : agrees s a b := by
  have h (k : ℕ) (e : s=k) (h : ∀ b : Fin (k+2), ∀ a : Fin (b.val+1), agrees k a b) : agrees s a b := by
    subst s; exact h ⟨b,by omega⟩ ⟨a,by change a<b+1; omega⟩

  by_cases eq : s=0
  · exact h 0 eq level0

  by_cases eq : s=1
  · exact h 1 eq level1

  by_cases eq : s=2
  · exact h 2 eq level2

  by_cases eq : s=3
  · exact h 3 eq level3

  by_cases eq : s=4
  · exact h 4 eq level4

  by_cases eq : s=5
  · exact h 5 eq level5

  by_cases eq : s=6
  · exact h 6 eq level6

  by_cases eq : s=7
  · exact h 7 eq level7

  by_cases eq : s=8
  · exact h 8 eq level8

  by_cases eq : s=9
  · exact h 9 eq level9

  by_cases eq : s=10
  · exact h 10 eq level10

  by_cases eq : s=11
  · exact h 11 eq level11

  by_cases eq : s=12
  · exact h 12 eq level12

  by_cases eq : s=13
  · exact h 13 eq level13

  by_cases eq : s=14
  · exact h 14 eq level14

  by_cases eq : s=15
  · exact h 15 eq level15

  by_cases eq : s=16
  · exact h 16 eq level16

  omega

theorem table_lengths : ∀ s : Fin 18, ∀ b : Fin (s.val+1),
   ((((rowTable s)[b.val]?).getD [])).length = b.val+1 := by decide

theorem stored_out {s a b : ℕ} (hs : s≤17) (hb : b≤s) (lt : b<a) : stored s a b=0 := by
  unfold stored
  have hen := table_lengths ⟨s,by omega⟩ ⟨b,by change b<s+1; omega⟩
  change (((rowTable s)[b]?).getD []).length=b+1 at hen
  have le : (((rowTable s)[b]?).getD []).length≤a := by omega
  rw [List.getElem?_eq_none le]
  rfl

theorem table_correct (s a b : ℕ) (hs : s≤17) (hb : b≤s) :
    count denom numer s a b=stored s a b := by
  induction s generalizing a b with
  | zero =>
    obtain rfl : b=0 := by omega
    cases a <;> rfl
  | succ s ih =>
    by_cases h : a≤b
    · rw [count,
        (show stored (s+1) a b = _ from table_step (by omega) h hb)]
      unfold layer
      simp only [if_pos h]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      have hz' : z≤s := by simpa using hz
      rw [ih _ _ (by omega) hz',ih _ _ (by omega) hz']
    · rw [count_out _ _ _ _ _ (by omega),stored_out hs hb (by omega)]

theorem evaluated : count denom numer 17 0 0 = (7605345962936517377435650735324293611520,⟨-524228962328144024049097856230419399555,6458196065707174829411496511095183539325⟩) := by
  rw [table_correct 17 0 0 (by decide) (by decide)]
  rfl

end Parking
