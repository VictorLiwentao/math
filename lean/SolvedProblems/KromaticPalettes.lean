module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
namespace KromaticBridge
open Finset
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def sideAdj (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) : A⊕B → A⊕B → Prop
  | .inl x,.inl y => G.Adj x y
  | .inr x,.inr y => H.Adj x y
  | .inl x,.inr y | .inr y,.inl x => x≠u ∨ y≠v

def nearGraph (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) : SimpleGraph (A⊕B) where
  Adj := sideAdj G H u v
  symm := ⟨by
    rintro (x|x) (y|y) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    · exact (show H.Adj x y from h).symm⟩
  loopless := ⟨by rintro (x|x) <;> first | exact G.loopless.irrefl x | exact H.loopless.irrefl x⟩

def independent {U : Type*} (G : SimpleGraph U) (s : Finset U) := ∀ x∈s, ∀ y∈s, ¬G.Adj x y

/-- One support per color. The supports are independent, cover all
vertices, and their cardinalities are precisely the monomial exponents. -/
def valid {U : Type*} (G : SimpleGraph U) {m} (w : Fin m→ℕ) (s : Fin m→Finset U) :=
  (∀ i, independent G (s i)) ∧ (∀ x, ∃ i, x∈s i) ∧ ∀ i, (s i).card = w i

abbrev Colorings {U : Type*} (G : SimpleGraph U) {m} (w : Fin m→ℕ) :=
  {s : Fin m→Finset U // valid G w s}

noncomputable def kromatic {U : Type*} (G : SimpleGraph U) {m} (w : Fin m→ℕ) := Nat.card (Colorings G w)

def across (u : A) (v : B) (s : Finset A) (t : Finset B) :=
  ∀ x∈s, ∀ y∈t, x=u ∧ y=v

theorem split_independent {G : SimpleGraph A} {H : SimpleGraph B} {u v} {s : Finset A} {t : Finset B} :
    independent (nearGraph G H u v) (s.disjSum t) ↔ independent G s ∧ independent H t ∧ across u v s t := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h (.inl x) (by simp [hx]) (.inl y) (by simp [hy]),
      fun x hx y hy => h (.inr x) (by simp [hx]) (.inr y) (by simp [hy]),?_⟩
    intro x hx y hy
    have no := h (.inl x) (by simp [hx]) (.inr y) (by simp [hy])
    change ¬(x≠u ∨ y≠v) at no
    simpa using no
  · rintro ⟨a,b,c⟩ (x|x) hx (y|y) hy <;> simp only [Finset.inl_mem_disjSum,Finset.inr_mem_disjSum] at hx hy
    · exact a _ hx _ hy
    · obtain ⟨rfl,rfl⟩ := c x hx y hy
      simp [nearGraph,sideAdj]
    · obtain ⟨rfl,rfl⟩ := c y hy x hx
      simp [nearGraph,sideAdj]
    · exact b _ hx _ hy

/-- An independent color either uses vertices in a single side (possibly
none) or is exactly the two distinguished endpoints. -/
inductive Atom (A B : Type*) where
  | pure (s : Finset A) (t : Finset B)
  | both
deriving DecidableEq

def Atom.read (u : A) (v : B) : Atom A B → Finset (A⊕B)
  | .pure s t => s.disjSum t
  | .both => ({u}:Finset A).disjSum {v}

def Atom.encode (s : Finset (A⊕B)) : Atom A B :=
  if s.toLeft.Nonempty ∧ s.toRight.Nonempty then .both else .pure s.toLeft s.toRight

def Atom.admissible (G : SimpleGraph A) (H : SimpleGraph B) : Atom A B → Prop
  | .pure s t => independent G s ∧ independent H t ∧ (s=∅ ∨ t=∅)
  | .both => True

def Atom.left : Atom A B → Finset A
  | .pure s _ => s
  | .both => ∅

def Atom.right : Atom A B → Finset B
  | .pure _ t => t
  | .both => ∅

def Atom.degree : Atom A B → ℕ
  | .pure s t => s.card+t.card
  | .both => 2

theorem Atom.decode {G : SimpleGraph A} {H : SimpleGraph B} {u v} {s : Finset (A⊕B)}
    (ok : independent (nearGraph G H u v) s) :
    (Atom.encode s).read u v = s ∧ (Atom.encode s).admissible G H := by
  have split := (split_independent (G := G) (H := H) (u := u) (v := v) (s := s.toLeft) (t := s.toRight)).mp (s.toLeft_disjSum_toRight.symm ▸ ok)
  unfold Atom.encode
  split
  next both =>
    obtain ⟨a,ha⟩ := both.1
    obtain ⟨b,hb⟩ := both.2
    have aa : s.toLeft={u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(split.2.2 a ha b hb).1 ▸ ha,fun x hx => (split.2.2 x hx b hb).1⟩
    have bb : s.toRight={v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(split.2.2 a ha b hb).2 ▸ hb,fun y hy => (split.2.2 a ha y hy).2⟩
    exact ⟨by simpa [aa,bb,Atom.read] using s.toLeft_disjSum_toRight,True.intro⟩
  next other =>
    exact ⟨s.toLeft_disjSum_toRight, split.1,split.2.1,by by_cases e : s.toLeft=∅; exact Or.inl e; exact Or.inr (by by_contra nz; exact other ⟨Finset.nonempty_iff_ne_empty.mpr e,Finset.nonempty_iff_ne_empty.mpr nz⟩)⟩

theorem Atom.encode_read {G : SimpleGraph A} {H : SimpleGraph B} {u v} {a : Atom A B} (ok : a.admissible G H) :
    Atom.encode (a.read u v) = a ∧ independent (nearGraph G H u v) (a.read u v) := by
  cases a with
  | both =>
    refine ⟨by simp [Atom.encode,Atom.read],split_independent.mpr ⟨?_,?_,?_⟩⟩
    · simp [independent]
    · simp [independent]
    · simp [across]
  | pure s t =>
    obtain ⟨hs,ht,emp⟩ := ok
    refine ⟨?_,split_independent.mpr ⟨hs,ht,?_⟩⟩
    · simp only [Atom.encode,Atom.read, Finset.toLeft_disjSum,Finset.toRight_disjSum]
      rcases emp with rfl|rfl <;> simp
    · rcases emp with rfl|rfl <;> simp [across]

theorem Atom.size_read (u : A) (v : B) (a : Atom A B) : (a.read u v).card=a.degree := by
  cases a <;> simp [Atom.read,Atom.degree]

theorem Atom.read_l (u : A) (v : B) (a : Atom A B) (x : A) :
    Sum.inl x∈a.read u v ↔ x∈a.left ∨ (a=.both ∧ x=u) := by
  cases a <;> simp [Atom.read,Atom.left]
theorem Atom.read_r (u : A) (v : B) (a : Atom A B) (x : B) :
    Sum.inr x∈a.read u v ↔ x∈a.right ∨ (a=.both ∧ x=v) := by
  cases a <;> simp [Atom.read,Atom.right]

def suitable (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m}
    (w : Fin m→ℕ) (p : Fin m→Atom A B) :=
  (∀ i, (p i).admissible G H) ∧ (∀ x, ∃ i, x∈(p i).left ∨ (p i=.both ∧ x=u)) ∧
    (∀ y, ∃ i, y∈(p i).right ∨ (p i=.both ∧ y=v)) ∧ ∀ i, (p i).degree=w i

abbrev Palettes (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m} (w : Fin m→ℕ) :=
  {p // suitable G H u v w p}

def paletteEquiv (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m} (w : Fin m→ℕ) :
    Colorings (nearGraph G H u v) w ≃ Palettes G H u v w where
  toFun s := ⟨fun i => Atom.encode (s.val i),by
    let h := fun i => Atom.decode (s.2.1 i)
    refine ⟨fun i => (h i).2,?_,?_,fun i => ?_⟩
    · intro x; obtain ⟨i,hi⟩ := s.2.2.1 (.inl x)
      exact ⟨i,(Atom.read_l u v _ x).mp ((h i).1.symm ▸ hi)⟩
    · intro x; obtain ⟨i,hi⟩ := s.2.2.1 (.inr x)
      exact ⟨i,(Atom.read_r u v _ x).mp ((h i).1.symm ▸ hi)⟩
    · rw [← Atom.size_read u v, (h i).1, s.2.2.2]⟩
  invFun p := ⟨fun i => (p.val i).read u v,by
    refine ⟨fun i => (Atom.encode_read (p.2.1 i)).2,?_,fun i => (Atom.size_read _ _ _).trans (p.2.2.2.2 i)⟩
    rintro (x|y)
    · obtain ⟨i,h⟩ := p.2.2.1 x; exact ⟨i,(Atom.read_l _ _ _ _).mpr h⟩
    · obtain ⟨i,h⟩ := p.2.2.2.1 y; exact ⟨i,(Atom.read_r _ _ _ _).mpr h⟩⟩
  left_inv s := Subtype.ext (funext fun i => (Atom.decode (s.2.1 i)).1)
  right_inv p := Subtype.ext (funext fun i => (Atom.encode_read (p.2.1 i)).1)

end KromaticBridge
