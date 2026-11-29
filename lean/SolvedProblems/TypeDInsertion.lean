module

public import SolvedProblems.TypeDSignedCodes
public import SolvedProblems.TypeDRows
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace TypeDEulerian
open Polynomial Finset
noncomputable section

theorem front_descent {n} (i : Fin (2*(n+2))) (j : Fin (2*(n+1))) :
    letter (minus j) ((magnitude i).succAbove (magnitude j)) > letter (minus i) (magnitude i) ↔
      j.val<cut (n+1) i.val := by
  have bi := i.isLt
  have bj := j.isLt
  by_cases hi : i.val≤n+1 <;> by_cases hj : j.val≤n <;>
    simp [letter,minus,val_above,magnitude,cut,hi,hj,show (n+2)-1=n+1 by omega] <;>
    (repeat' split) <;> omega

theorem descent_step {n} (i : Fin (2*(n+3))) (c : SignedCode (n+2)) :
    descentCount (word (n:=n+3) (i,c)) = descentCount (word c)+
      if c.1.val < cut (n+2) i.val then 1 else 0 := by
  let z := word (n:=n+3) (i,c)
  have old (u v : Fin (n+2)) : z u.succ > z v.succ ↔ word c u>word c v :=
    compare_above _ _ _ _ _
  have top (u v : Fin (n+2)) : z u.succ+z v.succ<0 ↔ word c u+word c v<0 :=
    sum_above _ _ _ _ _
  have front : z 1>z 0 ↔ c.1.val<cut (n+2) i.val := front_descent i c.1
  change descentCount z = _
  unfold descentCount
  rw [Fin.sum_univ_succ]
  change (if z (Fin.last (n+1)).succ+z (Fin.last n).castSucc.succ<0 then 1 else 0) +
    ((if z 1>z 0 then 1 else 0) +
      ∑ j : Fin (n+1), if z j.succ.succ>z j.castSucc.succ then 1 else 0)=_
  simp_rw [top,front,old]
  omega

theorem negative_step {n} (i : Fin (2*(n+1))) (c : SignedCode n) :
    negativeCount (signs (n:=n+1) (i,c))=(if minus i then 1 else 0)+negativeCount (signs c) := by
  unfold negativeCount
  rw [Fin.sum_univ_succ]
  rfl

def term {n} (q : ℝ) (c : SignedCode (n+2)) : Poly :=
  C (q^negativeCount (signs c))*X^descentCount (word c)

/-- The literal sum over all signed permutations. Coordinates run from right to left. -/
def groupPolynomial (q : ℝ) (n : ℕ) : Poly :=
  ∑ s : SignedPermutation (n+2), C (q^negativeCount s.2)*
    X^descentCount (fun j => letter (s.2 j) (s.1 j))

theorem group_eq_codes (q : ℝ) (n : ℕ) :
    groupPolynomial q n=∑ c : SignedCode (n+2),term q c := by
  let e := Equiv.ofBijective _ (signedPermutation_bijective (n+2))
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem term_step {n} (q : ℝ) (i : Fin (2*(n+3))) (c : SignedCode (n+2)) :
    term q (n:=n+1) (i,c) = C (weight q (n+2) i.val) *
      (if c.1.val<cut (n+2) i.val then X*term q c else term q c) := by
  unfold term
  rw [negative_step,descent_step,pow_add,pow_add,map_mul]
  by_cases s : i.val≤n+2
  · have hneg : ¬ n+2 < i.val := not_lt_of_ge s
    by_cases h : c.1.val<cut (n+2) i.val <;> simp [weight,minus,s,h,hneg] <;> ring
  · have hneg : n+2 < i.val := lt_of_not_ge s
    by_cases h : c.1.val<cut (n+2) i.val <;> simp [weight,minus,s,h,hneg] <;> ring

end
end TypeDEulerian
