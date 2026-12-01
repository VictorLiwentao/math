module

public import SolvedProblems.ProfiniteArithmeticRelations

@[expose] public section
namespace ProfiniteGraph.Coding.Second
open Function

theorem def_zero : DefGraph (fun _=>0) := diagram (equal .zero (var 1)) (by intros;simp [Expr.eval])
theorem def_succ : DefGraph Nat.succ := diagram (equal (add (var 0) .one) (var 1)) (by intros;simp [Expr.eval,Op.eval])
theorem def_left : DefGraph (fun n : ℕ=>n.unpair.1) := by
  apply diagram (exN 2 (equal (pair (var 1) (var 2)) (var 0)))
  intro v S;simp [Expr.eval,Op.eval,update_of_ne]
  exact ⟨by rintro ⟨z,e⟩;rw [←e,Nat.unpair_pair],fun h=>⟨(v 0).unpair.2,by simpa [←h] using Nat.pair_unpair (v 0)⟩⟩
theorem def_right : DefGraph (fun n : ℕ=>n.unpair.2) := by
  apply diagram (exN 2 (equal (pair (var 2) (var 1)) (var 0)))
  intro v S;simp [Expr.eval,Op.eval,update_of_ne]
  exact ⟨by rintro ⟨z,e⟩;rw [←e,Nat.unpair_pair],fun h=>⟨(v 0).unpair.1,by simpa [←h] using Nat.pair_unpair (v 0)⟩⟩

abbrev atGraph (s : ℕ) (x y : Expr) := member (pair x y) s
@[simp] theorem eval_atGraph (v S s x y) : eval v S (atGraph s x y) ↔ Nat.pair (x.eval v) (y.eval v)∈S s := eval_member ..

theorem def_comp {f g} (hf : DefGraph f) (hg : DefGraph g) : DefGraph (fun n=>f (g n)) := by
  apply useGraphs hf hg;intro s A B
  refine ⟨graphCode s (exN 2 (conj (atGraph B (var 0) (var 2)) (atGraph A (var 2) (var 1)))),?_⟩
  intro v S F G;unfold Graph at F G;simp [eval_graphCode,Graph,F,G,Expr.eval,Op.eval,update_of_ne]

theorem def_pair {f g} (hf : DefGraph f) (hg : DefGraph g) : DefGraph (fun n=>Nat.pair (f n) (g n)) := by
  apply useGraphs hf hg;intro s A B
  let p:=exN 2 (exN 3 (conj (atGraph A (var 0) (var 2))
    (conj (atGraph B (var 0) (var 3)) (equal (pair (var 2) (var 3)) (var 1)))))
  refine ⟨graphCode s p,?_⟩
  intro v S F G;unfold Graph at F G;simp only [eval_graphCode,p,eval_exN,eval_conj,eval_atGraph,eval_equal,Expr.eval,Op.eval,F,G,Graph]
  simp [update_of_ne,exists_and_left]

def recurrence (s A B : ℕ) : C :=
  let x:=var 0;let n:=var 1;let y:=var 2;let prev:=var 3
  conj (allN 0 (allN 2 (iffCode (atGraph s (pair x .zero) y) (atGraph A x y))))
    (allN 0 (allN 1 (allN 2 (iffCode (atGraph s (pair x (add n .one)) y)
      (exN 3 (conj (atGraph s (pair x n) prev) (atGraph B (pair x (pair n prev)) y)))))))

theorem eval_recurrence (s A B : ℕ) (v S) :
    eval v S (recurrence s A B) ↔
    (∀x y,Nat.pair (Nat.pair x 0) y∈S s ↔ Nat.pair x y∈S A) ∧
    (∀x n y,Nat.pair (Nat.pair x (n+1)) y∈S s ↔ ∃w,Nat.pair (Nat.pair x n) w∈S s ∧ Nat.pair (Nat.pair x (Nat.pair n w)) y∈S B) := by
  simp [recurrence,Expr.eval,Op.eval,update_of_ne]

/-- Recursion is specified by its base and successor graphs on all natural
indices. Induction gives both existence and uniqueness of each indicated output. -/
theorem def_prec {f g} (hf : DefGraph f) (hg : DefGraph g) :
    DefGraph (Nat.unpaired fun x n=>Nat.rec (f x) (fun i prev=>g (Nat.pair x (Nat.pair i prev))) n) := by
  apply useGraphs hf hg;intro s A B
  refine ⟨recurrence s A B,?_⟩
  intro v S F G
  unfold Graph at F G
  let r (x n : ℕ) : ℕ := Nat.rec (f x) (fun i prev=>g (Nat.pair x (Nat.pair i prev))) n
  rw [eval_recurrence]
  constructor
  · rintro ⟨base,step⟩
    have eq (x n y : ℕ) : Nat.pair (Nat.pair x n) y∈S s ↔ r x n=y := by
      induction n generalizing y with
      | zero=>exact (base x y).trans (F x y)
      | succ n ih=>
        rw [step]
        change _ ↔ g (Nat.pair x (Nat.pair n (r x n)))=y
        simp only [ih,G,exists_eq_left']
    intro z y
    simpa [Nat.unpaired,r] using eq z.unpair.1 z.unpair.2 y
  · intro H
    have eq (x n y : ℕ) : Nat.pair (Nat.pair x n) y∈S s ↔ r x n=y := by simpa [Nat.unpaired,r] using H (Nat.pair x n) y
    constructor
    · intro x y;exact (eq x 0 y).trans (F x y).symm
    · intro x n y;rw [eq];simp only [eq,G,exists_eq_left'];rfl

theorem definable_primitive_graph {f : ℕ→ℕ} (h : Primrec f) : DefGraph f := by
  have h' := Primrec.nat_iff.mp h
  clear h
  induction h' with
  | zero=>exact def_zero
  | succ=>exact def_succ
  | left=>exact def_left
  | right=>exact def_right
  | pair _ _ hf hg=>exact def_pair hf hg
  | comp _ _ hf hg=>exact def_comp hf hg
  | prec _ _ hf hg=>exact def_prec hf hg

end ProfiniteGraph.Coding.Second
