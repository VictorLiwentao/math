module

public import SolvedProblems.ProfiniteComputableArithmeticTower
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Reduce

@[expose] public section
namespace ProfiniteGraph.Coding
open Function Encodable Denumerable
/-- Mathlib's denumerable tree type supplies one fixed effective numbering. We
use its constructors as syntax tags only. -/
abbrev C := Nat.Partrec.Code
abbrev label (n : ℕ) : C := ofNat C n
abbrev val (c : C) := encode c
@[simp] theorem val_label (n : ℕ) : val (label n)=n := encode_ofNat ..

def bottom : C := .zero
def top : C := .succ
def neg (p : C) := Nat.Partrec.Code.rfind' p
def conj (p q : C) := Nat.Partrec.Code.pair p q
def imp (p q : C) := neg (conj p (neg q))

namespace Pure
/-- Terms of the pure group language with variable names in ℕ. -/
def term {G : Type*} [Group G] (v : ℕ→G) : C→G
  | .comp n _=>v (val n)
  | .pair a b=>term v a*term v b
  | .rfind' a=>(term v a)⁻¹
  | _=>1

def eval {G : Type*} [Group G] (v : ℕ→G) : C→Prop
  | .succ=>True
  | .comp a b=>term v a=term v b
  | .rfind' p=>¬eval v p
  | .pair p q=>eval v p ∧ eval v q
  | .prec n p=>∀g,eval (update v (val n) g) p
  | _=>False

def var (i : ℕ) := Nat.Partrec.Code.comp (label i) .zero
def all (i : ℕ) := Nat.Partrec.Code.prec (label i)
@[simp] theorem term_var {G : Type*} [Group G] (v : ℕ→G) (i : ℕ) : term v (var i)=v i := by simp [var,term]
@[simp] theorem eval_all {G : Type*} [Group G] (v : ℕ→G) (i : ℕ) (p : C) :
    eval v (all i p) ↔ ∀g,eval (update v i g) p := by simp [all,eval]
@[simp] theorem eval_imp {G : Type*} [Group G] (v : ℕ→G) (p q : C) :
    eval v (imp p q) ↔ (eval v p→eval v q) := by
  classical
  simp [imp,neg,conj,eval]
end Pure

namespace Second
/-- The four atomic relations are equality, addition, multiplication, membership,
with spare tags also denoting membership. -/
def atom (k a b c : ℕ) := Nat.Partrec.Code.comp (label k) (label (Nat.pair a (Nat.pair b c)))
def allN (n : ℕ) := Nat.Partrec.Code.prec (label (2*n))
def allS (n : ℕ) := Nat.Partrec.Code.prec (label (2*n+1))

def atomic (v : ℕ→ℕ) (S : ℕ→Set ℕ) (k a b c : ℕ) : Prop :=
  if k=0 then v a=v b else if k=1 then v a+v b=v c else if k=2 then v a*v b=v c else v a∈S b

def eval (v : ℕ→ℕ) (S : ℕ→Set ℕ) : C→Prop
  | .succ=>True
  | .comp k p=>atomic v S (val k) (val p).unpair.1 (val p).unpair.2.unpair.1 (val p).unpair.2.unpair.2
  | .rfind' p=>¬eval v S p
  | .pair p q=>eval v S p ∧ eval v S q
  | .prec tag p=>if val tag%2=0 then ∀a,eval (update v (val tag/2) a) S p
      else ∀A,eval v (update S (val tag/2) A) p
  | _=>False
@[simp] theorem eval_atom (v S k a b c) : eval v S (atom k a b c) ↔ atomic v S k a b c := by simp [atom,eval]
@[simp] theorem eval_allN (v S n p) : eval v S (allN n p) ↔ ∀a,eval (update v n a) S p := by simp [allN,eval]
@[simp] theorem eval_allS (v S n p) : eval v S (allS n p) ↔ ∀A,eval v (update S n A) p := by simp [allS,eval,show (2*n+1)/2=n by omega]
@[simp] theorem eval_imp (v S p q) : eval v S (imp p q) ↔ (eval v S p→eval v S q) := by
  classical
  simp [imp,neg,conj,eval]
end Second

/-- Quote a fixed typed group formula using the given names for free variables
and consecutive fresh names for its local binders. -/
def quoteTerm {n} (x : Fin n→ℕ) : GTerm n→C
  | .one=>.zero
  | .var a=>Pure.var (x a)
  | .mul t u=>.pair (quoteTerm x t) (quoteTerm x u)
  | .inv t=>.rfind' (quoteTerm x t)

def quoteGroup {n} (x : Fin n→ℕ) (base : ℕ) : GFormula n→C
  | .eq t u=>.comp (quoteTerm x t) (quoteTerm x u)
  | .neg p=>neg (quoteGroup x base p)
  | .conj p q=>conj (quoteGroup x base p) (quoteGroup x base q)
  | .all p=>Pure.all base (quoteGroup (Fin.cons base x) (base+1) p)

theorem quoteTerm_correct {n G} [Group G] (x : Fin n→ℕ) (v : ℕ→G) (t : GTerm n) :
    Pure.term v (quoteTerm x t)=t.eval (v ∘ x) := by
  induction t <;> simp [quoteTerm,Pure.term,GTerm.eval, *]

theorem update_names {n} {A : Type*} (x : Fin n→ℕ) (base : ℕ) (bound : ∀i,x i<base) (v : ℕ→A) (a : A) :
    update v base a ∘ Fin.cons base x=Fin.cons a (v ∘ x) := by
  funext j;refine Fin.cases ?_ (fun i=>?_) j <;> simp [Function.comp_def,ne_of_lt (bound _)]

theorem next_bound {n} (x : Fin n→ℕ) (b : ℕ) (h : ∀i,x i<b) (j : Fin (n+1)) : (Fin.cons b x : Fin (n+1)→ℕ) j<b+1 :=
  Fin.cases (Nat.lt_succ_self _) (fun i=>Nat.lt_succ_of_lt (h i)) j

theorem quoteGroup_correct {n G} [Group G] (x : Fin n→ℕ) (b : ℕ) (h : ∀i,x i<b) (v : ℕ→G) (p : GFormula n) :
    Pure.eval v (quoteGroup x b p) ↔ p.eval (v ∘ x) := by
  induction p generalizing b v with
  | eq t u=>simp [quoteGroup,Pure.eval,quoteTerm_correct,GFormula.eval]
  | neg p ih=>exact not_congr (ih x b h v)
  | conj p q ih jh=>exact and_congr (ih x b h v) (jh x b h v)
  | all p ih=>
    simp only [quoteGroup,Pure.eval_all,GFormula.eval]
    apply forall_congr';intro g
    exact (ih _ _ (next_bound x b h) _).trans (by rw [update_names x b h v g])

end ProfiniteGraph.Coding
