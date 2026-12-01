module

public import SolvedProblems.ResistanceQueryStrategy
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace ResistanceQuery
abbrev Label (m : ℕ) := Bool ⊕ (Fin m × Bool)
abbrev Request (m : ℕ) := Label m × Label m

def ticket {m : ℕ} (x : Request m) : Option (Fin m × Fin m) :=
  match x with
  | (.inr (i,false),.inr (j,true)) => some (i,j)
  | (.inr (j,true),.inr (i,false)) => some (i,j)
  | _ => none

def miss {m : ℕ} (x : Request m) : ℝ :=
  if x.1=x.2 then 0 else match x with
    | (.inl _,.inl _) => 1/(m:ℝ)
    | (.inr _,.inr _) => 3/4
    | _ => 3/8+1/(4*(m:ℝ))

def base {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Request m) : ℝ :=
  match ticket x with
  | none => miss x
  | some (i,j) => if σ i=j then 1/2 else miss x

def edgeIndex {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Label m) : Option (Fin m) :=
  match x with
  | .inl _ => none
  | .inr (i,false) => some i
  | .inr (j,true) => some (σ.symm j)

def marked {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (x : Label m) : Prop :=
  ∃i∈S,edgeIndex σ x=some i

def Agreement {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (sw : Request m→ℝ) : Prop :=
  ∀x, x.1=x.2 ∨ ¬(marked σ S x.1 ∧ marked σ S x.2) → sw x=base σ x

def discoveries {m : ℕ} (σ : Equiv.Perm (Fin m)) {q : ℕ} (A : Strategy (Request m) q) (seen : Finset (Fin m)) : Finset (Fin m) :=
  match A with
  | .done _ => seen
  | .ask x next => match ticket x with
    | none => discoveries σ (next (miss x)) seen
    | some (i,j) => if σ i=j then discoveries σ (next (1/2)) (insert i seen) else discoveries σ (next (miss x)) seen

def history {Q : Type} {q : ℕ} (A : Strategy Q q) (oracle : Q→ℝ) : List Q :=
  match A with
  | .done _ => []
  | .ask x next => x::history (next (oracle x)) oracle

theorem history_length {Q : Type} {q : ℕ} (A : Strategy Q q) (f : Q→ℝ) : (history A f).length=q := by
  induction A with
  | done=>rfl
  | ask x next ih=>simp [history,ih]

theorem eval_eq_of_history {Q : Type} {q : ℕ} (A : Strategy Q q) (f g : Q→ℝ)
    (h : ∀x∈history A f,g x=f x) : eval A g=eval A f := by
  induction A with
  | done=>rfl
  | ask x next ih=>
    simp only [eval,h x (List.mem_cons_self ..)]
    apply ih;intro y hy;exact h _ (List.mem_cons_of_mem _ hy)

end ResistanceQuery
