module

public import SolvedProblems.AffineCompactOrders
public import Mathlib.Logic.Relation

@[expose] public section
namespace AffineCompact
namespace TwoSAT
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

/-- The variables of the paper's instance are the ordered incomparable pairs. -/
@[ext] structure Pair (P : A → A → Prop) where
  src : A
  dst : A
  ne : src ≠ dst
  noForward : ¬ P src dst
  noBackward : ¬ P dst src

def Pair.swap (p : Pair P) : Pair P := ⟨p.dst,p.src,p.ne.symm,p.noBackward,p.noForward⟩

def Pair.move (g : Aut P) (p : Pair P) : Pair P where
  src := g.ord p.src
  dst := g.ord p.dst
  ne h := p.ne (g.ord.injective h)
  noForward h := p.noForward ((g.rel _ _).mp h)
  noBackward h := p.noBackward ((g.rel _ _).mp h)

inductive Clause (V : Type*) where
  | opposite : V → V → Clause V
  | implies : V → V → Clause V

def Clause.eval {V : Type*} (f : V → Bool) : Clause V → Prop
  | .opposite x y => f y = !(f x)
  | .implies x y => f x = true → f y = true

def Clause.move (g : Aut P) : Clause (Pair P) → Clause (Pair P)
  | .opposite x y => .opposite (x.move g) (y.move g)
  | .implies x y => .implies (x.move g) (y.move g)

/-- A forbidden simultaneous orientation creates a nonempty directed cycle. -/
def Edge (p q : Pair P) (x y : A) : Prop :=
  P x y ∨ (x = p.src ∧ y = p.dst) ∨ (x = q.src ∧ y = q.dst)

def Cyclic (p q : Pair P) : Prop := ∃ a, Relation.TransGen (Edge p q) a a

inductive Constraint (P : A → A → Prop) : Clause (Pair P) → Prop where
  | opposite (p) : Constraint P (.opposite p p.swap)
  | forbid (p q) (cycle : Cyclic p q) : Constraint P (.implies p q.swap)

def Solution (P : A → A → Prop) (f : Pair P → Bool) : Prop :=
  ∀ c, Constraint P c → c.eval f

def FinitelySupported (f : Pair P → Bool) : Prop :=
  ∃ E : Finset A, ∀ (g : Aut P), (∀ a ∈ E, g.ord a = a) → ∀ p, f (p.move g) = f p

theorem constraint_invariant (g : Aut P) {c} (h : Constraint P c) : Constraint P (c.move g) := by
  cases h with
  | opposite p => exact .opposite _
  | forbid p q cycle =>
    apply Constraint.forbid (p.move g) (q.move g)
    obtain ⟨a,ha⟩ := cycle
    refine ⟨g.ord a, ?_⟩
    have maps {b c : A} (e : Edge p q b c) : Edge (p.move g) (q.move g) (g.ord b) (g.ord c) := by
      rcases e with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ((g.rel _ _).mpr h)
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    exact ha.lift g.ord (fun _ _ e => maps e)

omit [LinearOrder A] in
private theorem order_solves (o : OrderExtension P) (ir : ∀ a, ¬P a a) :
    ∃ f : Pair P → Bool, Solution P f := by
  classical
  let f (p : Pair P) := decide (o.le p.src p.dst)
  have flip (p : Pair P) : f p.swap = !(f p) := by
    change decide (o.le p.dst p.src) = !decide (o.le p.src p.dst)
    by_cases h : o.le p.src p.dst
    · have nh : ¬o.le p.dst p.src := fun h' => p.ne (o.ordered.antisymm _ _ h h')
      simp [h,nh]
    · simp [h,(o.ordered.total p.src p.dst).resolve_left h]
  refine ⟨f, fun c hc => ?_⟩
  cases hc with
  | opposite p => exact flip p
  | forbid p q cycle =>
    intro hp
    rw [flip]
    by_contra! hq
    have qtrue : f q = true := by simpa using hq
    let lt (a b : A) := o.le a b ∧ a ≠ b
    have forward {a b} (edge : Edge p q a b) : lt a b := by
      rcases edge with bg | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨o.extends_poset bg, fun e => ir _ (e ▸ bg)⟩
      · exact ⟨of_decide_eq_true hp,p.ne⟩
      · exact ⟨of_decide_eq_true qtrue,q.ne⟩
    have chain {a b} (h : Relation.TransGen (Edge p q) a b) : lt a b := by
      induction h with
      | single ab => exact forward ab
      | tail _ bc ab =>
        obtain ⟨hle,hne⟩ := forward bc
        exact ⟨o.ordered.trans _ _ _ ab.1 hle, fun e => hne (o.ordered.antisymm _ _ hle (e ▸ ab.1))⟩
    obtain ⟨a,hh⟩ := cycle
    exact (chain hh).2 rfl

omit [LinearOrder A] in
/-- In the ground universe an actual global linear extension gives a solution
of the whole instance and of every one of its finite subinstances. -/
theorem ground_solution (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬P a a) :
    ∃ f : Pair P → Bool, Solution P f := by
  let r (a b : A) := a = b ∨ P a b
  let : IsPartialOrder A r := {
    refl _ := Or.inl rfl
    trans := by rintro a b c (rfl | h) (rfl | q) <;> first | exact Or.inl rfl | exact Or.inr h | exact Or.inr q | exact Or.inr (tr h q)
    antisymm := by rintro a b (e | h) (e' | q) <;> first | exact e | exact e'.symm | exact (ir a (tr h q)).elim }
  obtain ⟨le,ord,incl⟩ := extend_partialOrder r
  exact order_solves (P := P) ⟨le,ord,fun {a b} h => incl _ _ (Or.inr h)⟩ ir

end TwoSAT
end AffineCompact
