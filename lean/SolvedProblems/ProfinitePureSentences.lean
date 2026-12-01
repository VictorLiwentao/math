module

public import SolvedProblems.ProfiniteGraphWitnesses

@[expose] public section
namespace ProfiniteGraph
/-- Terms and formulas of the pure language of groups with de Bruijn variables. -/
inductive GTerm (n : ℕ)
  | var (j : Fin n)
  | one
  | mul (t u : GTerm n)
  | inv (t : GTerm n)
deriving DecidableEq, Repr

namespace GTerm
variable {n : ℕ} {G : Type*} [Group G]
def eval (v : Fin n→G) : GTerm n→G
  | .var i=>v i
  | .one=>1
  | .mul x y=>x.eval v*y.eval v
  | .inv x=>(x.eval v)⁻¹

def lift : GTerm n→GTerm (n+1)
  | .var i=>.var i.succ
  | .one=>.one
  | .mul x y=>.mul x.lift y.lift
  | .inv x=>.inv x.lift

@[simp] theorem eval_lift (v : Fin n→G) (g : G) (x : GTerm n) :
    x.lift.eval (Fin.cons g v)=x.eval v := by induction x <;> simp [eval,lift, *]

def pow (x : GTerm n) : ℕ→GTerm n
  | 0=>.one
  | k+1=>.mul (x.pow k) x

@[simp] theorem eval_pow (v : Fin n→G) (x : GTerm n) (k : ℕ) : (x.pow k).eval v=(x.eval v)^k := by
  induction k <;> simp [pow,eval,pow_succ, *]

def conjugate (g x : GTerm n) := (g.mul x).mul g.inv
@[simp] theorem eval_conjugate (v : Fin n→G) (g x : GTerm n) :
    (conjugate g x).eval v=g.eval v*x.eval v*(g.eval v)⁻¹ := rfl

end GTerm

inductive GFormula : ℕ→Type
  | eq {n} (t u : GTerm n) : GFormula n
  | neg {n} (φ : GFormula n) : GFormula n
  | conj {n} (φ ψ : GFormula n) : GFormula n
  | all {n} (φ : GFormula (n+1)) : GFormula n
deriving Repr

namespace GFormula
variable {n : ℕ} {G : Type*} [Group G]

def eval : {n : ℕ}→GFormula n→(Fin n→G)→Prop
  | _,.eq t u,v=>t.eval v=u.eval v
  | _,.neg φ,v=>¬φ.eval v
  | _,.conj φ ψ,v=>φ.eval v ∧ ψ.eval v
  | _,.all φ,v=>∀g : G,φ.eval (Fin.cons g v)

def disj (φ ψ : GFormula n) := neg (conj φ.neg ψ.neg)
def imp (φ ψ : GFormula n) := disj φ.neg ψ
def iff' (φ ψ : GFormula n) := conj (imp φ ψ) (imp ψ φ)
def ex (φ : GFormula (n+1)) := neg (all φ.neg)

@[simp] theorem eval_disj (φ ψ : GFormula n) (v : Fin n→G) : (disj φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  classical
  simp [disj,eval] <;> tauto
@[simp] theorem eval_imp (φ ψ : GFormula n) (v : Fin n→G) : (imp φ ψ).eval v ↔ (φ.eval v→ψ.eval v) := by
  classical
  simp [imp,eval] <;> tauto
@[simp] theorem eval_iff (φ ψ : GFormula n) (v : Fin n→G) : (iff' φ ψ).eval v ↔ (φ.eval v↔ψ.eval v) := by
  simp only [iff',eval,eval_imp,iff_def]
@[simp] theorem eval_ex (φ : GFormula (n+1)) (v : Fin n→G) : (ex φ).eval v ↔ ∃g : G,φ.eval (Fin.cons g v) := by
  classical
  simp [ex,eval]

def comm (g x : GTerm n) := eq (g.mul x) (x.mul g)
@[simp] theorem eval_comm (g x : GTerm n) (v : Fin n→G) : (comm g x).eval v ↔ Commute (g.eval v) (x.eval v) := Iff.rfl

def witness (p : ℕ) (x : GTerm n) : GFormula n :=
  conj (eq (x.pow p) .one) (ex (conj (neg (eq (.conjugate (.var 0) x.lift) x.lift))
    (all (disj (eq (.conjugate (.var 0) x.lift.lift) x.lift.lift)
      (eq (.conjugate (.var 0) x.lift.lift) (.conjugate (.var (Fin.succ 0)) x.lift.lift))))))

@[simp] theorem eval_witness (v : Fin n→G) (p : ℕ) (x : GTerm n) :
    (witness p x).eval v ↔ Witness p (x.eval v) := by
  simp only [witness,eval,GTerm.eval_pow,GTerm.eval,GTerm.eval_lift,eval_ex,eval_disj,GTerm.eval_conjugate,
    Fin.cons_zero,Fin.cons_succ,Witness]

end GFormula
end ProfiniteGraph
