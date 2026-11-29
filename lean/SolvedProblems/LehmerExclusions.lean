module

public import SolvedProblems.LehmerLiteralOrbits
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace Lehmer
open Finset

/-- The masks that survive the obstruction tests in lengths two and three. -/
def pairMask (m : ℕ) := m∈([0,1,2,3,6,7] : List ℕ)

def increasingThree : Code 3 := (tick 2 0,tick 1 0,tick 0 0,())

def decreasingThree : Code 3 := (tick 2 2,tick 1 1,tick 0 0,())

def tripleMask (p : Code 3) (m : ℕ) := m∈([2,3,14,15]:List ℕ) ∨
  (m∈([6,7]:List ℕ) ∧ (p=increasingThree ∨ p=decreasingThree))

set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem fails200_4 : ¬homomesic (k := 2) ((0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (0,0,()) 4)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (0,0,()) 4 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (0,0,()) 4 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails200_5 : ¬homomesic (k := 2) ((0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (0,0,()) 5)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (0,0,()) 5 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (0,0,()) 5 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails210_4 : ¬homomesic (k := 2) ((1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (1,0,()) 4)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (1,0,()) 4 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (1,0,()) 4 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails210_5 : ¬homomesic (k := 2) ((1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (1,0,()) 5)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (1,0,()) 5 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (1,0,()) 5 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem pair_mask_necessary (p : Code 2) (m : Fin 8) (h : homomesic (k := 2) p m) : pairMask m := by
  rcases p with ⟨a,b,t⟩
  cases t
  fin_cases a <;> fin_cases b <;> fin_cases m
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · exact False.elim (fails200_4 h)
  · exact False.elim (fails200_5 h)
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · exact False.elim (fails210_4 h)
  · exact False.elim (fails210_5 h)
  · simp [pairMask]
  · simp [pairMask]

theorem fails3000_0 : ¬homomesic (k := 3) ((0,0,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_1 : ¬homomesic (k := 3) ((0,0,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_4 : ¬homomesic (k := 3) ((0,0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_5 : ¬homomesic (k := 3) ((0,0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_8 : ¬homomesic (k := 3) ((0,0,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_9 : ¬homomesic (k := 3) ((0,0,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_12 : ¬homomesic (k := 3) ((0,0,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_13 : ¬homomesic (k := 3) ((0,0,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_0 : ¬homomesic (k := 3) ((0,1,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_1 : ¬homomesic (k := 3) ((0,1,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_6 : ¬homomesic (k := 3) ((0,1,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_7 : ¬homomesic (k := 3) ((0,1,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_8 : ¬homomesic (k := 3) ((0,1,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_9 : ¬homomesic (k := 3) ((0,1,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_10 : ¬homomesic (k := 3) ((0,1,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_11 : ¬homomesic (k := 3) ((0,1,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_12 : ¬homomesic (k := 3) ((0,1,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_13 : ¬homomesic (k := 3) ((0,1,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_4 : ¬homomesic (k := 3) ((1,0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_5 : ¬homomesic (k := 3) ((1,0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_6 : ¬homomesic (k := 3) ((1,0,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_7 : ¬homomesic (k := 3) ((1,0,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_8 : ¬homomesic (k := 3) ((1,0,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_9 : ¬homomesic (k := 3) ((1,0,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_10 : ¬homomesic (k := 3) ((1,0,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_11 : ¬homomesic (k := 3) ((1,0,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_4 : ¬homomesic (k := 3) ((1,1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_5 : ¬homomesic (k := 3) ((1,1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_6 : ¬homomesic (k := 3) ((1,1,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_7 : ¬homomesic (k := 3) ((1,1,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_8 : ¬homomesic (k := 3) ((1,1,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_9 : ¬homomesic (k := 3) ((1,1,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_10 : ¬homomesic (k := 3) ((1,1,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_11 : ¬homomesic (k := 3) ((1,1,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_0 : ¬homomesic (k := 3) ((2,0,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_1 : ¬homomesic (k := 3) ((2,0,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_6 : ¬homomesic (k := 3) ((2,0,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_7 : ¬homomesic (k := 3) ((2,0,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_8 : ¬homomesic (k := 3) ((2,0,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_9 : ¬homomesic (k := 3) ((2,0,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_10 : ¬homomesic (k := 3) ((2,0,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_11 : ¬homomesic (k := 3) ((2,0,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_12 : ¬homomesic (k := 3) ((2,0,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_13 : ¬homomesic (k := 3) ((2,0,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_0 : ¬homomesic (k := 3) ((2,1,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_1 : ¬homomesic (k := 3) ((2,1,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_4 : ¬homomesic (k := 3) ((2,1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_5 : ¬homomesic (k := 3) ((2,1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_8 : ¬homomesic (k := 3) ((2,1,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_9 : ¬homomesic (k := 3) ((2,1,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_12 : ¬homomesic (k := 3) ((2,1,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_13 : ¬homomesic (k := 3) ((2,1,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_10 : ¬homomesic (k := 3) ((0,0,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (0,0,0,()) 10)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (0,0,0,()) 10 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (0,0,0,()) 10 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3000_11 : ¬homomesic (k := 3) ((0,0,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (0,0,0,()) 11)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (0,0,0,()) 11 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (0,0,0,()) 11 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3210_10 : ¬homomesic (k := 3) ((2,1,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (2,1,0,()) 10)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (2,1,0,()) 10 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (2,1,0,()) 10 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3210_11 : ¬homomesic (k := 3) ((2,1,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (2,1,0,()) 11)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (2,1,0,()) 11 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (2,1,0,()) 11 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3010_4 : ¬homomesic (k := 3) ((0,1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (0,1,0,()) 4)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (0,1,0,()) 4 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (0,1,0,()) 4 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3010_5 : ¬homomesic (k := 3) ((0,1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (0,1,0,()) 5)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (0,1,0,()) 5 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (0,1,0,()) 5 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3200_4 : ¬homomesic (k := 3) ((2,0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (2,0,0,()) 4)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (2,0,0,()) 4 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (2,0,0,()) 4 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3200_5 : ¬homomesic (k := 3) ((2,0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (2,0,0,()) 5)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (2,0,0,()) 5 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (2,0,0,()) 5 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3100_0 : ¬homomesic (k := 3) ((1,0,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 0)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 0 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 0 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3100_1 : ¬homomesic (k := 3) ((1,0,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 1)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 1 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 1 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3100_12 : ¬homomesic (k := 3) ((1,0,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 12)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 12 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 12 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3100_13 : ¬homomesic (k := 3) ((1,0,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 13)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 13 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 13 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_0 : ¬homomesic (k := 3) ((1,1,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 0)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 0 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 0 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_1 : ¬homomesic (k := 3) ((1,1,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 1)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 1 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 1 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_12 : ¬homomesic (k := 3) ((1,1,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 12)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 12 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 12 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_13 : ¬homomesic (k := 3) ((1,1,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 13)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 13 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 13 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem triple_mask_necessary (p : Code 3) (m : Fin 16) (h : homomesic (k := 3) p m) : tripleMask p m := by
  rcases p with ⟨a,b,c,t⟩
  cases t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m
  · exact False.elim (fails3000_0 h)
  · exact False.elim (fails3000_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3000_4 h)
  · exact False.elim (fails3000_5 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3000_8 h)
  · exact False.elim (fails3000_9 h)
  · exact False.elim (fails3000_10 h)
  · exact False.elim (fails3000_11 h)
  · exact False.elim (fails3000_12 h)
  · exact False.elim (fails3000_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3010_0 h)
  · exact False.elim (fails3010_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3010_4 h)
  · exact False.elim (fails3010_5 h)
  · exact False.elim (fails3010_6 h)
  · exact False.elim (fails3010_7 h)
  · exact False.elim (fails3010_8 h)
  · exact False.elim (fails3010_9 h)
  · exact False.elim (fails3010_10 h)
  · exact False.elim (fails3010_11 h)
  · exact False.elim (fails3010_12 h)
  · exact False.elim (fails3010_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3100_0 h)
  · exact False.elim (fails3100_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3100_4 h)
  · exact False.elim (fails3100_5 h)
  · exact False.elim (fails3100_6 h)
  · exact False.elim (fails3100_7 h)
  · exact False.elim (fails3100_8 h)
  · exact False.elim (fails3100_9 h)
  · exact False.elim (fails3100_10 h)
  · exact False.elim (fails3100_11 h)
  · exact False.elim (fails3100_12 h)
  · exact False.elim (fails3100_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3110_0 h)
  · exact False.elim (fails3110_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3110_4 h)
  · exact False.elim (fails3110_5 h)
  · exact False.elim (fails3110_6 h)
  · exact False.elim (fails3110_7 h)
  · exact False.elim (fails3110_8 h)
  · exact False.elim (fails3110_9 h)
  · exact False.elim (fails3110_10 h)
  · exact False.elim (fails3110_11 h)
  · exact False.elim (fails3110_12 h)
  · exact False.elim (fails3110_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3200_0 h)
  · exact False.elim (fails3200_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3200_4 h)
  · exact False.elim (fails3200_5 h)
  · exact False.elim (fails3200_6 h)
  · exact False.elim (fails3200_7 h)
  · exact False.elim (fails3200_8 h)
  · exact False.elim (fails3200_9 h)
  · exact False.elim (fails3200_10 h)
  · exact False.elim (fails3200_11 h)
  · exact False.elim (fails3200_12 h)
  · exact False.elim (fails3200_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3210_0 h)
  · exact False.elim (fails3210_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3210_4 h)
  · exact False.elim (fails3210_5 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3210_8 h)
  · exact False.elim (fails3210_9 h)
  · exact False.elim (fails3210_10 h)
  · exact False.elim (fails3210_11 h)
  · exact False.elim (fails3210_12 h)
  · exact False.elim (fails3210_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl

end Lehmer
