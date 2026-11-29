module

public import SolvedProblems.TypeDInsertion
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace TypeDEulerian
open Polynomial Finset
noncomputable section

def part (q : ℝ) (n : ℕ) (i : Fin (2*(n+2))) : Poly :=
  ∑ c : SignedCode (n+1),term q (n:=n) (i,c)

def parts (q : ℝ) (n : ℕ) := List.ofFn (part q n)

theorem splice_total (l : List Poly) (k : ℕ) : splice l k=l.sum+(X-1)*(l.take k).sum := by
  have e := congrArg List.sum (l.take_append_drop k)
  rw [List.sum_append] at e
  unfold splice; rw [←e]; ring

theorem splice_weighted {a : Type} [Fintype a] {n} (f : Fin n→a→Poly) (w : ℝ) (k : ℕ) :
    (∑ j, ∑ c, C w*(if j.val<k then X*f j c else f j c)) =
      C w*splice (List.ofFn fun j => ∑ c,f j c) k := by
  simp_rw [←mul_sum]
  congr 1
  let F := fun j => ∑ c,f j c
  calc
    _ = ∑ j : Fin n, (F j+(if j.val<k then (X-1)*F j else 0)) := by
      apply sum_congr rfl; intro j _
      by_cases h : j.val<k <;> simp [F,h,←mul_sum] <;> ring
    _ = _ := by
      rw [sum_add_distrib,splice_total,List.sum_ofFn,List.sum_take_ofFn,←sum_filter,←mul_sum]
      
theorem parts_next (q : ℝ) (n : ℕ) : parts q (n+1)=next q (n+2) (parts q n) := by
  unfold parts next
  apply congrArg List.ofFn
  funext i
  change (∑ c : Fin (2*(n+2))×SignedCode (n+1),term q (n:=n+1) (i,c))=_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin (2*(n+2)), ∑ c : SignedCode (n+1), C (weight q (n+2) i.val)*
        (if j.val<cut (n+2) i.val then X*term q (n:=n) (j,c) else term q (n:=n) (j,c)) := by
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro c _
      exact term_step q i (j,c)
    _ = _ := splice_weighted (fun j c => term q (n:=n) (j,c)) _ _

theorem part_two (q : ℝ) (i : Fin 4) :
    part q 0 i=C (1+q)*(![1,X,C q*X,C q*X^2] : Fin 4→Poly) i := by
  change (∑ c : Fin 2×Unit,term q (n:=0) (i,c))=_
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_unique]
  fin_cases i
  · change C (q^0)*X^0+C (q^1)*X^0=C (1+q)*(1)
    simp <;> ring
  · change C (q^0)*X^1+C (q^1)*X^1=C (1+q)*(X)
    simp <;> ring
  · change C (q^1)*X^1+C (q^2)*X^1=C (1+q)*(C q*X)
    simp <;> ring
  · change C (q^1)*X^2+C (q^2)*X^2=C (1+q)*(C q*X^2)
    simp <;> ring

theorem row_two (q : ℝ) : parts q 0=(rows q 0).map (fun p => C (1+q)*p) := by
  change [part q 0 0,part q 0 1,part q 0 2,part q 0 3]=_
  rw [part_two,part_two,part_two,part_two]; rfl

theorem list_scale_sum (a : ℝ) (l : List Poly) :
    (l.map (fun p => C a*p)).sum=C a*l.sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih,mul_add]

theorem next_scale (w q : ℝ) (n : ℕ) (l : List Poly) :
    next q n (l.map (fun p => C w*p))=(next q n l).map (fun p => C w*p) := by
  rw [next,next,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,splice,← List.map_take,← List.map_drop,list_scale_sum]
  ring

theorem row_enumeration (q : ℝ) (n : ℕ) :
    parts q n=(rows q n).map (fun p => C (1+q)*p) := by
  induction n with
  | zero => exact row_two q
  | succ n ih => rw [parts_next,ih,rows,next_scale]

theorem signed_identity (q : ℝ) (n : ℕ) :
    groupPolynomial q n=C (1+q)*(rows q n).sum := by
  rw [group_eq_codes,←list_scale_sum,←row_enumeration]
  unfold parts; rw [List.sum_ofFn]
  exact Fintype.sum_prod_type _

end
end TypeDEulerian
