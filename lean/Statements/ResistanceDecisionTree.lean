module

public import Mathlib.Data.Real.Basic

@[expose] public section
namespace ResistanceQuery

/-- A deterministic adaptive exact-real oracle decision tree with the given query budget. -/
inductive Strategy (Q : Type) : ℕ→Type
  | done (answer : Bool) : Strategy Q 0
  | ask {q : ℕ} (query : Q) (next : ℝ→Strategy Q q) : Strategy Q (q+1)

def eval {Q : Type} {q : ℕ} (A : Strategy Q q) (oracle : Q→ℝ) : Bool :=
  match A with
  | .done b => b
  | .ask x next => eval (next (oracle x)) oracle

end ResistanceQuery
