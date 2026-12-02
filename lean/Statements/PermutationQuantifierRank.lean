module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace PermutationLimit.Logic

/-- The two strict order relations and logical equality. -/
inductive Relation
  | eq | position | value

/-- First-order formulas of the relational permutation language, with variables
indexed by the current context. Bound variables have de Bruijn index zero. -/
inductive Formula : ℕ → Type
  | falsum {n} : Formula n
  | atom {n} (r : Relation) (x y : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | all {n} (p : Formula (n + 1)) : Formula n

def Formula.depth {n} : Formula n → ℕ
  | .falsum | .atom .. => 0
  | .imp p q => max p.depth q.depth
  | .all p => p.depth + 1

def Formula.holds (w : List ℕ) {n} (p : Formula n) (v : Fin n → Fin w.length) : Prop :=
  match p with
  | .falsum => False
  | .atom .eq x y => v x = v y
  | .atom .position x y => v x < v y
  | .atom .value x y => w.get (v x) < w.get (v y)
  | .imp p q => p.holds w v → q.holds w v
  | .all p => ∀ x, p.holds w (Fin.cases x v)

def models (w : List ℕ) (p : Formula 0) : Prop := p.holds w Fin.elim0

/-- Existential quantification, conjunction and negation are expressed in the
complete Boolean basis of implication and falsity. -/
def Formula.neg {n} (p : Formula n) : Formula n := .imp p .falsum
def Formula.conj {n} (p q : Formula n) : Formula n := (p.imp q.neg).neg
def Formula.ex {n} (p : Formula (n+1)) : Formula n := (Formula.all p.neg).neg

def firstMinimumSentence : Formula 0 :=
  Formula.ex (.all ((Formula.atom .position 0 1).neg.conj (Formula.atom .value 0 1).neg))

private theorem low_rank_transfer {u w : List ℕ} (hu : 0 < u.length) (hw : 0 < w.length)
    {n} (p : Formula n) (h : p.depth + n ≤ 1)
    (a : Fin n → Fin u.length) (b : Fin n → Fin w.length) :
    p.holds u a ↔ p.holds w b := by
  induction p with
  | falsum => rfl
  | atom r x y =>
    have he : x = y := Fin.ext (by have := x.isLt; have := y.isLt; simp [Formula.depth] at h; omega)
    subst y
    cases r <;> simp [Formula.holds]
  | imp p q ihp ihq =>
    simp only [Formula.depth] at h
    exact imp_congr (ihp (by omega) a b) (ihq (by omega) a b)
  | all p ih =>
    simp only [Formula.depth] at h
    constructor
    · intro hp y
      let x : Fin u.length := ⟨0,hu⟩
      exact (ih (by omega) (Fin.cases x a) (Fin.cases y b)).mp (hp x)
    · intro hp x
      let y : Fin w.length := ⟨0,hw⟩
      exact (ih (by omega) (Fin.cases x a) (Fin.cases y b)).mpr (hp y)

/-- Every sentence of quantifier rank at most one has the same truth value on
all nonempty words, including on any two nonempty permutations. -/
theorem rank_one_constant (p : Formula 0) (h : p.depth ≤ 1)
    (u w : List ℕ) (hu : 0 < u.length) (hw : 0 < w.length) :
    models u p ↔ models w p :=
  by
    change p.holds u _ ↔ p.holds w _
    apply low_rank_transfer hu hw
    exact h

theorem firstMinimumSentence_spec (w : List ℕ) :
    firstMinimumSentence.depth = 2 ∧
    (models w firstMinimumSentence ↔
      ∃ x : Fin w.length, ∀ y : Fin w.length, ¬ y < x ∧ ¬ w.get y < w.get x) := by
  classical
  constructor
  · rfl
  · have hone {α : Type} (x y : α) (a : Fin 0 → α) :
        Fin.cases y (Fin.cases x a) (1 : Fin 2) = x := rfl
    simp [models, hone, firstMinimumSentence, Formula.ex, Formula.conj,
      Formula.neg, Formula.holds]

/-- The permutations 12 and 21 already witness that no sentence of smaller
quantifier rank defines the initial-minimum event on the class of permutations. -/
theorem firstMinimumSentence_minimal (p : Formula 0) (hp : p.depth < 2) :
    ¬ ∀ w : List ℕ, w.Perm (List.range w.length) →
      (models w p ↔ models w firstMinimumSentence) := by
  intro h
  have increasing := (h [0,1] (by decide)).mpr
  have decreasing := (h [1,0] (by decide)).mp
  have inc : models [0,1] p := increasing ((firstMinimumSentence_spec _).2.mpr (by
    exact ⟨0, fun y => ⟨by change ¬ y.val < 0; omega,
      by change ¬ _ < 0; omega⟩⟩))
  have dec := decreasing ((rank_one_constant p (by omega) [0,1] [1,0] (by decide) (by decide)).mp inc)
  obtain ⟨x,hx⟩ := (firstMinimumSentence_spec _).2.mp dec
  have hx0 : x = 0 := Fin.ext (by
    have := (hx 0).1
    change ¬ 0 < x.val at this
    change x.val = 0
    omega)
  subst x
  have h10 := (hx 1).2
  exact h10 (by decide)

end PermutationLimit.Logic
