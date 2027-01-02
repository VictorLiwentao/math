import DMM.Modular
import Mathlib.Tactic.LinearCombination

/-! Kernel normalization for two-by-two determinants in a chart.
Only the sparse polynomials of a Pair are used here. -/
namespace DMM.Bezout
def atomL (p : Pair) := mul p.pos (constGrid 1)
def atomR (p : Pair) := mul p.neg (constGrid 1)
def crossL (p r : Pair) := merge (mul p.pos (atomL r)) (mul p.neg (atomR r))
def crossR (p r : Pair) := merge (mul p.neg (atomL r)) (mul p.pos (atomR r))

variable {K : Type*} [Field K] (x y z : K)
lemma atom_val (p : Pair) :
    val x y z (atomL p) - val x y z (atomR p) = atPoint x y z p := by
  unfold atomL atomR
  rw [mul_val,mul_val]
  simp [atPoint,val,constGrid,Row.eval]

lemma cross_val (p r : Pair) :
    val x y z (crossL p r) - val x y z (crossR p r) =
      atPoint x y z p * atPoint x y z r := by
  unfold crossL crossR
  rw [merge_val,merge_val,mul_val,mul_val,mul_val,mul_val,← atom_val x y z r]
  unfold atPoint
  ring

def DetEq (a b c d p : Pair) :=
  merge (padGrid 13) (merge (crossL a b) (merge (crossR c d) (atomR p))) =
    merge (padGrid 13) (merge (crossR a b) (merge (crossL c d) (atomL p)))

lemma det_val {a b c d p : Pair} (e : DetEq a b c d p) :
    atPoint x y z p = atPoint x y z a * atPoint x y z b -
      atPoint x y z c * atPoint x y z d := by
  have eq := congrArg (val x y z) e
  simp only [merge_val] at eq
  rw [← atom_val x y z p,← cross_val,← cross_val]
  linear_combination -eq
end DMM.Bezout
