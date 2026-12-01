module

public import SolvedProblems.ProfiniteArithmeticExpressions

@[expose] public section
namespace ProfiniteGraph.Coding.Second
open Function
def iffCode (p q : C) := conj (imp p q) (imp q p)
@[simp] theorem eval_iffCode (v S p q) : eval v S (iffCode p q) ↔ (eval v S p ↔ eval v S q) := by simp [iffCode,iff_def]

abbrev var := Expr.var
abbrev add := Expr.bin .add
abbrev mul := Expr.bin .mul
abbrev pair := Expr.bin .pair
def equal (e f : Expr) : C :=
  let k:=max e.bound f.bound
  exN k (exN (k+1) (conj (e.valueCode k (k+2)) (conj (f.valueCode (k+1) (k+2)) (eqc k (k+1)))))
def member (e : Expr) (s : ℕ) : C := exN e.bound (conj (e.valueCode e.bound (e.bound+1)) (memc e.bound s))

@[simp] theorem eval_member (v S e s) : eval v S (member e s) ↔ e.eval v∈S s := by
  simp only [member,eval_exN,eval_conj,Expr.value_correct e _ _ _ _ (Nat.le_succ _) (Nat.lt_succ_self _),
    Expr.stable e le_rfl,eval_memc,update_self,exists_eq_left']

@[simp] theorem eval_equal (v S e f) : eval v S (equal e f) ↔ e.eval v=f.eval v := by
  let k:=max e.bound f.bound
  have he : e.bound≤k:=le_max_left ..
  have hf : f.bound≤k:=le_max_right ..
  change eval v S (exN k (exN (k+1) (conj (e.valueCode k (k+2)) (conj (f.valueCode (k+1) (k+2)) (eqc k (k+1)))))) ↔ _
  simp only [eval_exN,eval_conj,eval_eqc,Expr.value_correct e _ _ _ _ (by omega : e.bound≤k+2) (by omega : k<k+2),
    Expr.value_correct f _ _ _ _ (by omega : f.bound≤k+2) (by omega : k+1<k+2),Expr.stable e (Nat.le_succ_of_le he),
    Expr.stable f (Nat.le_succ_of_le hf),Expr.stable e he,Expr.stable f hf,update_self,
    update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self k))]
  constructor
  · rintro ⟨_,_,rfl,rfl,H⟩;exact H
  · intro H;exact ⟨_,_,rfl,rfl,H⟩

/-- A set codes the entire graph of a total function with Mathlib's pairing. -/
def Graph (X : Set ℕ) (f : ℕ→ℕ) := ∀x y,Nat.pair x y∈X ↔ f x=y
def graphSet (f : ℕ→ℕ) := {z : ℕ | f z.unpair.1=z.unpair.2}
theorem graphSet_ok (f : ℕ→ℕ) : Graph (graphSet f) f := by intro x y;simp [graphSet]

def DefGraph (f : ℕ→ℕ) := ∀s : ℕ,∃p : C,∀v S,eval v S p ↔ Graph (S s) f
def graphCode (s : ℕ) (p : C) := allN 0 (allN 1 (iffCode (member (pair (var 0) (var 1)) s) p))

theorem eval_graphCode (v S s p) : eval v S (graphCode s p) ↔
    ∀x y,Nat.pair x y∈S s ↔ eval (update (update v 0 x) 1 y) S p := by
  simp [graphCode,Expr.eval,Op.eval,update_of_ne]

theorem diagram {f : ℕ→ℕ} (formula : C) (holds : ∀v S,eval v S formula ↔ f (v 0)=v 1) : DefGraph f := by
  intro s;refine ⟨graphCode s formula,fun v S=>?_⟩
  simp [eval_graphCode,holds,Graph,update_of_ne]

/-- The graph variables for two previously defined functions can be bound
locally around an arithmetical graph characterization. -/
theorem useGraphs {f g h : ℕ→ℕ} (hf : DefGraph f) (hg : DefGraph g)
    (make : ∀s A B,∃p,∀v S,Graph (S A) f→Graph (S B) g→(eval v S p ↔ Graph (S s) h)) : DefGraph h := by
  intro s
  let A:=s+1;let B:=s+2
  obtain ⟨pf,F⟩:=hf A
  obtain ⟨pg,G⟩:=hg B
  obtain ⟨p,P⟩:=make s A B
  refine ⟨exS A (exS B (conj pf (conj pg p))),fun v S=>?_⟩
  simp only [eval_exS,eval_conj,F,G,update_self,update_of_ne (by dsimp [A,B];omega : A≠B)]
  constructor
  · rintro ⟨a,b,fa,gb,hp⟩
    have x:=(P v (update (update S A a) B b) (by simpa [A,B,update_of_ne] using fa) (by simpa using gb)).mp hp
    simpa [A,B,update_of_ne] using x
  · intro H
    let a:=graphSet f;let b:=graphSet g
    refine ⟨a,b,graphSet_ok _,graphSet_ok _,(P v _ ?_ ?_).mpr ?_⟩
    · simpa [A,B,update_of_ne] using graphSet_ok f
    · simpa using graphSet_ok g
    · simpa [A,B,update_of_ne] using H

end ProfiniteGraph.Coding.Second
