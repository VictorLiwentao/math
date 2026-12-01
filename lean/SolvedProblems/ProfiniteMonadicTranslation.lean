module

public import SolvedProblems.ProfiniteGraphInterpretation
public import SolvedProblems.ProfinitePureSentences

@[expose] public section
namespace ProfiniteGraph
namespace GFormula
variable {n : ℕ} {G : Type*} [Group G]
def first {n : ℕ} : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
@[simp] theorem first_zero {n : ℕ} : first (n:=n)=(0 : Fin (n+1)) := rfl
def same (x y : GTerm n) : GFormula n :=
  all (iff' (comm (.var first) x.lift) (comm (.var first) y.lift))
def edge (x y : GTerm n) : GFormula n :=
  conj (neg (same x y)) (ex (conj (witness 3 (.var first))
    (all (iff' (comm (.var first) (.var (Fin.succ first))) (iff' (comm (.var first) x.lift.lift) (comm (.var first) y.lift.lift))))))

@[simp] theorem eval_same (v : Fin n→G) (x y : GTerm n) :
    (same x y).eval v ↔ SameVertex (x.eval v) (y.eval v) := by
  simp only [same,eval,eval_iff,eval_comm,GTerm.eval,GTerm.eval_lift,first_zero,Fin.cons_zero,SameVertex]
@[simp] theorem eval_edge (v : Fin n→G) (x y : GTerm n) :
    (edge x y).eval v ↔ Incident (x.eval v) (y.eval v) := by
  simp only [edge,eval,eval_same,eval_ex,eval_witness,eval_iff,eval_comm,GTerm.eval,GTerm.eval_lift,first_zero,Fin.cons_zero,Fin.cons_succ,Incident]
end GFormula

/-- Full monadic second-order graph formulas, indexed by the numbers of free
individual and set variables. The two quantifiers range over vertices and every subset. -/
inductive MFormula : ℕ→ℕ→Type
  | equal {i j} (a b : Fin i) : MFormula i j
  | edge {i j} (a b : Fin i) : MFormula i j
  | mem {i j} (a : Fin i) (b : Fin j) : MFormula i j
  | neg {i j} (φ : MFormula i j) : MFormula i j
  | conj {i j} (φ ψ : MFormula i j) : MFormula i j
  | allV {i j} (φ : MFormula (i+1) j) : MFormula i j
  | allS {i j} (φ : MFormula i (j+1)) : MFormula i j
deriving Repr

namespace MFormula
open Element
def eval {V : Type*} (R : V→V→Prop) : {i j : ℕ}→MFormula i j→(Fin i→V)→(Fin j→Set V)→Prop
  | _,_,.equal a b,v,_=>v a=v b
  | _,_,.edge a b,v,_=>R (v a) (v b)
  | _,_,.mem a b,v,s=>v a∈s b
  | _,_,.neg φ,v,s=>¬φ.eval R v s
  | _,_,.conj φ ψ,v,s=>φ.eval R v s ∧ ψ.eval R v s
  | _,_,.allV φ,v,s=>∀a,φ.eval R (Fin.cons a v) s
  | _,_,.allS φ,v,s=>∀S : Set V,φ.eval R v (Fin.cons S s)

def translate : {i j n : ℕ}→MFormula i j→(Fin i→Fin n)→(Fin j→Fin n)→GFormula n
  | _,_,_,.equal a b,v,_=>.same (.var (v a)) (.var (v b))
  | _,_,_,.edge a b,v,_=>.edge (.var (v a)) (.var (v b))
  | _,_,_,.mem a b,v,s=>.neg (.comm (.var (s b)) (.var (v a)))
  | _,_,_,.neg φ,v,s=>.neg (φ.translate v s)
  | _,_,_,.conj φ ψ,v,s=>.conj (φ.translate v s) (ψ.translate v s)
  | _,_,_,.allV φ,v,s=>.all (.imp (.witness 5 (.var 0))
      (φ.translate (Fin.cons 0 (Fin.succ ∘ v)) (Fin.succ ∘ s)))
  | _,_,_,.allS φ,v,s=>.all (φ.translate (Fin.succ ∘ v) (Fin.cons 0 (Fin.succ ∘ s)))

theorem translate_correct {V : Type*} [LinearOrder V] {R : V→V→Prop} {i j n : ℕ}
    (φ : MFormula i j) (v : Fin i→Fin n) (s : Fin j→Fin n) (g : Fin n→Element R)
    (X : Fin i→V) (S : Fin j→Set V) (hX : ∀a,RepresentsVertex (g (v a)) (X a))
    (hS : ∀b z,S b z ↔ (g (s b)).bits z=true) :
    (φ.translate v s).eval g ↔ φ.eval (Linked R) X S := by
  induction φ generalizing n with
  | equal a b => exact (GFormula.eval_same ..).trans (vertex_equality (hX a) (hX b))
  | edge a b => exact (GFormula.eval_edge ..).trans (graph_recovery (hX a) (hX b))
  | mem a b =>
    change (¬Commute (g (s b)) (g (v a))) ↔ _
    rw [vertex_commute (hX a)]
    change (¬(g (s b)).bits (X a)=false) ↔ S b (X a)
    rw [Bool.not_eq_false];exact (hS b (X a)).symm
  | neg φ ih => exact not_congr (ih v s g X S hX hS)
  | conj φ ψ ih jh => exact and_congr (ih v s g X S hX hS) (jh v s g X S hX hS)
  | allV φ ih =>
    simp only [translate,GFormula.eval,GFormula.eval_imp,GFormula.eval_witness,GTerm.eval,Fin.cons_zero,eval]
    have step (z : V) (u : Element R) (uz : RepresentsVertex u z) :=
      ih (Fin.cons 0 (Fin.succ ∘ v)) (Fin.succ ∘ s) (Fin.cons u g) (Fin.cons z X) S
        (by intro a;refine Fin.cases ?_ (fun i=>?_) a <;> simp [uz,hX])
        (by intro b t;simpa using hS b t)
    constructor
    · intro h z
      exact (step z (vertex z) (vertex_rep z)).mp (h (vertex z) ((vertices_iff _).mpr ⟨z,vertex_rep _⟩))
    · intro h u hu
      obtain ⟨z,uz⟩:=(vertices_iff _).mp hu
      exact (step z u uz).mpr (h z)
  | allS φ ih =>
    simp only [translate,GFormula.eval,eval]
    have step (T : Set V) (u : Element R) (uT : ∀z,T z↔u.bits z=true) :=
      ih (Fin.succ ∘ v) (Fin.cons 0 (Fin.succ ∘ s)) (Fin.cons u g) X (Fin.cons T S)
        (by intro a;simpa using hX a)
        (by intro b z;refine Fin.cases ?_ (fun i=>?_) b <;> simp [uT,hS])
    constructor
    · classical
      intro h T
      exact (step T (sign fun z=>decide (z∈T)) (fun z=>by change z∈T ↔ decide (z∈T)=true;simp)).mp (h _)
    · intro h u
      exact (step {z|u.bits z=true} u (fun _=>Iff.rfl)).mpr (h _)

def sentence (φ : MFormula 0 0) : GFormula 0 := φ.translate Fin.elim0 Fin.elim0

theorem sentence_correct {V : Type*} [LinearOrder V] (R : V→V→Prop) (φ : MFormula 0 0) :
    φ.sentence.eval (Fin.elim0 : Fin 0→Element R) ↔ φ.eval (Linked R) Fin.elim0 Fin.elim0 :=
  translate_correct φ _ _ _ _ _ (fun a=>a.elim0) (fun a=>a.elim0)
end MFormula
end ProfiniteGraph
