module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace ReluClosedness

/-- Terms in the ordered-ring language with rational constants. -/
inductive Term (V : Type) where
  | var (v : V)
  | rat (q : ℚ)
  | add (a b : Term V)
  | neg (a : Term V)
  | mul (a b : Term V)

noncomputable def Term.eval {V} (σ : V → ℝ) : Term V → ℝ
  | .var v => σ v
  | .rat a => a
  | .add a b => a.eval σ + b.eval σ
  | .neg a => -a.eval σ
  | .mul a b => a.eval σ * b.eval σ

def Term.rename {V W} (f : V → W) : Term V → Term W
  | .var v => .var (f v)
  | .rat q => .rat q
  | .add a b => .add (a.rename f) (b.rename f)
  | .neg a => .neg (a.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)

@[simp] theorem Term.eval_rename {V W} (t : Term V) (f : V → W) (σ : W → ℝ) :
    (t.rename f).eval σ=t.eval (σ ∘ f) := by induction t <;> simp_all [eval,rename]

/-- Each existential node binds finitely many scalar variables. No function
variables, quantifiers over sets, or activation functions occur in this syntax. -/
inductive Formula : Type → Type 1 where
  | top {V} : Formula V
  | bot {V} : Formula V
  | eq {V} (a b : Term V) : Formula V
  | lt {V} (a b : Term V) : Formula V
  | conj {V} (p q : Formula V) : Formula V
  | disj {V} (p q : Formula V) : Formula V
  | neg {V} (p : Formula V) : Formula V
  | ex {V} (n : ℕ) (p : Formula (Fin n ⊕ V)) : Formula V

def Formula.holds {V : Type} (σ : V → ℝ) : Formula V → Prop
  | .top => True
  | .bot => False
  | .eq a b => a.eval σ=b.eval σ
  | .lt a b => a.eval σ<b.eval σ
  | .conj p q => p.holds σ ∧ q.holds σ
  | .disj p q => p.holds σ ∨ q.holds σ
  | .neg p => ¬p.holds σ
  | .ex _ p => ∃ x,p.holds (Sum.elim x σ)

def Formula.all {V} (n : ℕ) (p : Formula (Fin n ⊕ V)) : Formula V := .neg (.ex n (.neg p))

@[simp] theorem Formula.holds_all {V} (σ : V → ℝ) (n : ℕ) (p : Formula (Fin n ⊕ V)) :
    (Formula.all n p).holds σ ↔ ∀ x : Fin n → ℝ,p.holds (Sum.elim x σ) := by classical simp [all,holds]

def Formula.every {V : Type} {A : Type u} (L : List A) (f : A → Formula V) : Formula V :=
  L.foldr (fun a p => .conj (f a) p) .top

def Formula.any {V : Type} {A : Type u} (L : List A) (f : A → Formula V) : Formula V :=
  L.foldr (fun a p => .disj (f a) p) .bot

@[simp] theorem Formula.holds_every {V : Type} {A : Type u} (σ : V → ℝ) (L : List A) (f : A → Formula V) :
    (Formula.every L f).holds σ ↔ ∀ a∈L,(f a).holds σ := by
  induction L with | nil => simp [every,holds] | cons a l ih => simpa [every,holds] using and_congr_right (fun _ => ih)

@[simp] theorem Formula.holds_any {V : Type} {A : Type u} (σ : V → ℝ) (L : List A) (f : A → Formula V) :
    (Formula.any L f).holds σ ↔ ∃ a∈L,(f a).holds σ := by
  induction L with | nil => simp [any,holds] | cons a l ih => simpa [any,holds] using or_congr_right ih

inductive Expr (V : Type) where
  | polynomial (p : Term V)
  | add (a b : Expr V)
  | mul (a b : Expr V)
  | relu (a : Expr V)

noncomputable def Expr.eval {V} (σ : V → ℝ) : Expr V → ℝ
  | .polynomial p => p.eval σ
  | .add x y => x.eval σ+y.eval σ
  | .mul x y => x.eval σ*y.eval σ
  | .relu x => max 0 (x.eval σ)

def Expr.test {V} : Expr V → (Term V → Formula V) → Formula V
  | .polynomial p, test => test p
  | .add a b, test => a.test (fun u => b.test (fun v => test (.add u v)))
  | .mul a b, test => a.test (fun u => b.test (fun v => test (.mul u v)))
  | .relu a, test => a.test (fun u =>
    .disj (.conj (.lt u (.rat 0)) (test (.rat 0))) (.conj (.neg (.lt u (.rat 0))) (test u)))

theorem Expr.test_correct {V} (σ : V → ℝ) (e : Expr V) (predicate : Term V → Formula V) (prop : ℝ → Prop)
    (correct : ∀ t,(predicate t).holds σ ↔ prop (t.eval σ)) :
    (e.test predicate).holds σ ↔ prop (e.eval σ) := by
  induction e generalizing prop predicate with
  | polynomial p => exact correct p
  | add a b ha hb =>
    exact ha _ (fun x => prop (x+b.eval σ)) (fun u =>
      hb _ (fun y => prop (u.eval σ+y)) (fun v => correct (.add u v)))
  | mul a b ha hb =>
    exact ha _ (fun x => prop (x*b.eval σ)) (fun u =>
      hb _ (fun y => prop (u.eval σ*y)) (fun v => correct (.mul u v)))
  | relu a ha =>
    apply ha _ (fun x => prop (max 0 x))
    intro u
    by_cases h : u.eval σ < 0
    · simp [Formula.holds,Term.eval,correct,h,max_eq_left h.le]
    · simp [Formula.holds,Term.eval,correct,h,max_eq_right (le_of_not_gt h)]

def Expr.total {V} : List (Expr V) → Expr V
  | [] => .polynomial (.rat 0)
  | x::xs => .add x (total xs)

@[simp] theorem Expr.total_eval {V} (σ : V → ℝ) (l : List (Expr V)) :
    (total l).eval σ=(l.map (eval σ)).sum := by induction l <;> simp_all [total,eval,Term.eval]

def Term.total {V} : List (Term V) → Term V
  | [] => .rat 0
  | x::xs => .add x (total xs)

@[simp] theorem Term.total_eval {V} (σ : V → ℝ) (l : List (Term V)) :
    (total l).eval σ=(l.map (eval σ)).sum := by induction l <;> simp_all [total,eval]
end ReluClosedness
