module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Filter
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ExactQueries

abbrev Query (k v : Nat) := Fin k ↪ Fin v
abbrev Answer (k : Nat) := Fin k → Fin 2
abbrev System (k v : Nat) := Query k v → Finset (Answer k)

def Bounded {k v} (s : System k v) := ∀ q, (s q).card ≤ 2

def Consistent {k l v} (s : System k v) (t : System l v) :=
  ∀ (q : Query k v) (e : Fin l ↪ Fin k), ∃ a ∈ s q, ∃ b ∈ t (e.trans q), ∀ i, b i = a (e i)

def Solves {k v} (s : System k v) (h : Fin v → Fin 2) :=
  ∀ z : Query 2 v, ∃ (q : Query k v) (e : Fin 2 ↪ Fin k), (∀ i, q (e i) = z i) ∧
    ∃ a ∈ s q, ∀ i, a (e i) = h (z i)

def injLists (k v : Nat) : System k v := fun _ => Finset.univ.filter Function.Injective

theorem boundedInj {k v} (hk : k ≤ 2) : Bounded (injLists k v) := by
  intro _
  interval_cases k <;> unfold injLists <;> decide

theorem consistentInj {k l v} (hk : k ≤ 2) : Consistent (injLists k v) (injLists l v) := by
  intro q e
  let a : Fin k ↪ Fin 2 := Fin.castLEEmb hk
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.injective⟩,fun i => a (e i),?_,fun _ => rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.injective.comp e.injective⟩

def twoQuery {v} (x y : Fin v) (d : x ≠ y) : Query 2 v where
  toFun := ![x,y]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

theorem impossibleInj {k} (h : Fin 3 → Fin 2) : ¬ Solves (injLists k 3) h := by
  intro sol
  have inj : Function.Injective h := by
    intro x y eq
    by_contra ne
    let z := twoQuery x y ne
    obtain ⟨q,e,_,a,ha,agree⟩ := sol z
    have ai := (Finset.mem_filter.mp ha).2
    have same : a (e 0) = a (e 1) := (agree 0).trans (eq.trans (agree 1).symm)
    exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (ai same))
  have bad := Fintype.card_le_of_injective h inj
  simpa using bad

/-- No candidate choice of arities works in the literal all-input reading of
Bodor's exact-size partial-assignment theorem, already for two levels, alphabet,
list bound, and solution test size all equal to two. -/
theorem noUniversalArities (k l : Nat) (hl : l ≤ k) :
    ∃ (v : Nat) (s : System k v) (t : System l v),
      Bounded s ∧ Bounded t ∧ Consistent s t ∧
      (∀ h, ¬ Solves s h) ∧ (∀ h, ¬ Solves t h) := by
  classical
  by_cases size : k ≤ 2
  · exact ⟨3,injLists k 3,injLists l 3,boundedInj size,boundedInj (hl.trans size),
      consistentInj size,impossibleInj,impossibleInj⟩
  · refine ⟨2,fun _ => ∅,fun _ => ∅,fun _ => by simp,fun _ => by simp,?_,?_,?_⟩
    · intro q
      have bad := Fintype.card_le_of_injective q q.injective
      exact (size (by simpa using bad)).elim
    · intro h hs
      obtain ⟨q,e,_,a,ha,_⟩ := hs (Function.Embedding.refl _)
      exact Finset.notMem_empty _ ha
    · intro h hs
      obtain ⟨q,e,_,a,ha,_⟩ := hs (Function.Embedding.refl _)
      exact Finset.notMem_empty _ ha

structure Unary where
  Carrier : Type
  rel : Carrier → Prop

def Admits (I T : Unary) : Prop :=
  ∃ f : I.Carrier → T.Carrier, ∀ x, I.rel x → T.rel (f x)

def restrict (I : Unary) (U : Finset I.Carrier) : Unary :=
  ⟨U,fun x => I.rel x.val⟩

def FiniteObstruction (I T : Unary) : Prop := ∃ U, ¬ Admits (restrict I U) T

/-- Definition 3.2, for the single unary signature. -/
def Reduces (A B C D : Unary) (image : Unary → Unary) : Prop :=
  ∀ I, (Admits I C → Admits (image I) A) ∧ (Admits (image I) B → Admits I D) ∧
    (FiniteObstruction (image I) A → FiniteObstruction I C)

def full : Unary := ⟨Unit,fun _ => True⟩
def emptyRel : Unary := ⟨Unit,fun _ => False⟩

/-- Polymorphisms on the power of positive arity n+1. -/
def Pol (T : Unary) (n : Nat) :=
  {f : (Fin (n+1) → T.Carrier) → T.Carrier // ∀ x, (∀ i, T.rel (x i)) → T.rel (f x)}

def minor (T : Unary) {n m : Nat} (f : Pol T n) (π : Fin (n+1) → Fin (m+1)) : Pol T m :=
  ⟨fun y => f.val (y ∘ π),fun y hy => f.property (y ∘ π) (fun i => hy (π i))⟩

def fullOp (n : Nat) : Pol full n := ⟨fun _ => (),fun _ _ => trivial⟩
def emptyOp (n : Nat) : Pol emptyRel n := ⟨fun _ => (),fun _ all => (all 0).elim⟩

theorem uniqueFull (n : Nat) (f g : Pol full n) : f = g := Subtype.ext (funext fun _ => Subsingleton.elim (α := Unit) _ _)
theorem uniqueEmpty (n : Nat) (f g : Pol emptyRel n) : f = g := Subtype.ext (funext fun _ => Subsingleton.elim (α := Unit) _ _)

def polIso (n : Nat) : Pol full n ≃ Pol emptyRel n where
  toFun := fun _ => emptyOp n
  invFun := fun _ => fullOp n
  left_inv := fun _ => uniqueFull _ _ _
  right_inv := fun _ => uniqueEmpty _ _ _

/-- The positive-arity polymorphism minions are isomorphic, including coherence
for every coordinate map. Still no operation can satisfy the three clauses for
an all-input finite reduction from the empty-unary template to the full one. -/
theorem minionIsoWithoutReduction :
    (∃ e : ∀ n, Pol full n ≃ Pol emptyRel n, ∀ {n m} (f : Pol full n) (π : Fin (n+1) → Fin (m+1)),
      e m (minor full f π) = minor emptyRel (e n f) π) ∧
    ¬ ∃ image, Reduces full full emptyRel emptyRel image := by
  refine ⟨⟨polIso,fun _ _ => uniqueEmpty _ _ _⟩,?_⟩
  rintro ⟨image,h⟩
  have yes : Admits (image full) full := ⟨fun _ => (),fun _ _ => trivial⟩
  obtain ⟨f,hf⟩ := (h full).2.1 yes
  exact hf () trivial

end ExactQueries
