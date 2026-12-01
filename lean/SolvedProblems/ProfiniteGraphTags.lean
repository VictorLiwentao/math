module

public import SolvedProblems.ProfiniteArithmeticMatrix

@[expose] public section
namespace ProfiniteGraph.MFormula
open Set
variable {i j : ℕ}
def truth : MFormula i j := allV (equal 0 0)
def exV (φ : MFormula (i+1) j) := neg (allV φ.neg)
def imp (φ ψ : MFormula i j) := (φ.conj ψ.neg).neg

@[simp] theorem eval_truth {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) :
    truth.eval R v s := by simp [truth,eval]
@[simp] theorem eval_exV {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (φ : MFormula (i+1) j) :
    (exV φ).eval R v s ↔ ∃x,φ.eval R (Fin.cons x v) s := by classical simp [exV,eval]
@[simp] theorem eval_imp {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (φ ψ : MFormula i j) :
    (imp φ ψ).eval R v s ↔ (φ.eval R v s→ψ.eval R v s) := by classical simp [imp,eval]

theorem matrix_truth : Matrix (truth : MFormula i j) := .allV (.equal ..)
theorem matrix_exV {φ : MFormula (i+1) j} (h : Matrix φ) : Matrix (exV φ) := .neg (.allV (.neg h))
theorem matrix_imp {φ ψ : MFormula i j} (h : Matrix φ) (k : Matrix ψ) : Matrix (imp φ ψ) := .neg (.conj h (.neg k))

def leaf (v : Fin i) : MFormula i j := exV ((edge v.succ 0).conj (allV (imp (edge v.succ.succ 0) (equal 0 (Fin.succ 0)))))
def Leaf {V} (R : V→V→Prop) (x : V) := ∃y,R x y ∧ ∀z,R x z→z=y
theorem eval_leaf {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (a : Fin i) :
    (leaf a).eval R v s ↔ Leaf R (v a) := by simp [leaf,eval_exV,eval,eval_imp,Leaf]
theorem matrix_leaf (a : Fin i) : Matrix (leaf (j:=j) a) :=
  matrix_exV (.conj (.edge ..) (.allV (matrix_imp (.edge ..) (.equal ..))))

def avoids (a : Fin i) : List (Fin i)→MFormula i j
  | []=>truth
  | b::bs=>(neg (equal a b)).conj (avoids a bs)
theorem eval_avoids {V} (R : V→V→Prop) (v : Fin i→V) (s : Fin j→Set V) (a : Fin i) (l : List (Fin i)) :
    (avoids a l).eval R v s ↔ v a∉l.map v := by induction l <;> simp [avoids,eval, *]
theorem matrix_avoids (a : Fin i) (l : List (Fin i)) : Matrix (avoids (j:=j) a l) := by
  induction l with | nil => exact matrix_truth | cons b bs ih => exact .conj (.neg (.equal ..)) ih

def countLeaves : (d : ℕ)→{i : ℕ}→Fin i→List (Fin i)→MFormula i j
  | 0,_,_,_=>truth
  | d+1,_,v,l=>exV ((edge v.succ 0).conj ((leaf 0).conj ((avoids 0 (l.map Fin.succ)).conj
      (countLeaves d v.succ (0::l.map Fin.succ)))))

def Picks {V} (P : V→Prop) : ℕ→List V→Prop
  | 0,_=>True
  | n+1,l=>∃x,P x ∧ x∉l ∧ Picks P n (x::l)

theorem eval_countLeaves {V} (R : V→V→Prop) (s : Fin j→Set V) (d : ℕ) {i : ℕ} (v : Fin i→V) (x : Fin i) (l : List (Fin i)) :
    (countLeaves d x l).eval R v s ↔ Picks (fun y=>R (v x) y ∧ Leaf R y) d (l.map v) := by
  induction d generalizing i with
  | zero => simp [countLeaves,Picks]
  | succ d ih =>
    simp only [countLeaves,eval_exV,eval,eval_leaf,eval_avoids,Fin.cons_succ,Fin.cons_zero,ih,Picks,List.map_cons,List.map_map]
    apply exists_congr;intro y
    have list : List.map ((Fin.cons y v) ∘ Fin.succ) l=l.map v := rfl
    simp only [list,and_assoc]

theorem matrix_countLeaves (d : ℕ) {i : ℕ} (x : Fin i) (l : List (Fin i)) : Matrix (countLeaves (j:=j) d x l) := by
  induction d generalizing i with
  | zero => exact matrix_truth
  | succ d ih => exact matrix_exV (.conj (.edge ..) (.conj (matrix_leaf _) (.conj (matrix_avoids ..) (ih ..))))

def tag (d : ℕ) (a : Fin i) : MFormula i j := (countLeaves d a []).conj (neg (countLeaves (d+1) a []))
theorem matrix_tag (d : ℕ) (a : Fin i) : Matrix (tag (j:=j) d a) := .conj (matrix_countLeaves ..) (.neg (matrix_countLeaves ..))

theorem picks_embeddings {V : Type*} {P : V→Prop} (n : ℕ) (l : List V) : Picks P n l ↔
    ∃ f : Fin n→V,Function.Injective f ∧ ∀i,P (f i) ∧ f i∉l := by
  induction n generalizing l with
  | zero => exact ⟨fun _=>⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩,fun _=>trivial⟩
  | succ n ih =>
    constructor
    · rintro ⟨x,px,nx,rest⟩
      obtain ⟨f,inj,ok⟩:=(ih _).mp rest
      have diff : x∉range f := by rintro ⟨i,rfl⟩;exact (ok i).2 (.head _)
      refine ⟨Fin.cons x f,Fin.cons_injective_of_injective diff inj,?_⟩
      intro i
      exact Fin.cases ⟨px,nx⟩ (fun i=>⟨(ok i).1,fun hin=>(ok i).2 (.tail _ hin)⟩) i
    · rintro ⟨f,inj,ok⟩
      refine ⟨f 0,(ok 0).1,(ok 0).2,(ih _).mpr ⟨fun i=>f i.succ,inj.comp (Fin.succ_injective n),?_⟩⟩
      intro i;refine ⟨(ok _).1,?_⟩
      simp only [List.mem_cons,not_or]
      exact ⟨fun h=>Fin.succ_ne_zero _ (inj h),(ok _).2⟩
end ProfiniteGraph.MFormula
