module

public import Mathlib.Data.Finset.Card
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

def batch {Q : Type} : (qs : List Q)→(List (Q×ℝ)→Bool)→Strategy Q qs.length
  | [], out => .done (out [])
  | x::xs,out => .ask x (fun r=>batch xs (fun l=>out ((x,r)::l)))

theorem eval_batch {Q : Type} (qs : List Q) (oracle : Q→ℝ) (out : List (Q×ℝ)→Bool) :
    eval (batch qs out) oracle=out (qs.map (fun x=>(x,oracle x))) := by
  induction qs generalizing out with
  | nil => rfl
  | cons x xs ih => exact ih (fun l=>out ((x,oracle x)::l))
end ResistanceQuery
