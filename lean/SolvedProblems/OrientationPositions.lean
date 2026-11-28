module

public import SolvedProblems.RootedEnumerator
public import SolvedProblems.OrientationMinima
public import Mathlib.Data.Fintype.Option
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

namespace OrientationDeck
open RootedEnumerator

/-- Addresses of vertices in the usual finite rooted-tree presentation. -/
def Pos (t : Tree) : Type :=
  t.rec (motive := fun _ => Type) (fun k _ _ children => Option ((i : Fin k) × children i))

noncomputable instance finitePos (t : Tree) : Fintype (Pos t) := by
  induction t with
  | node k s t ih =>
    change Fintype (Option ((i : Fin k) × Pos (t i)))
    infer_instance

def root : (t : Tree) → Pos t
  | .node .. => none

def down (t : Tree) : Pos t → Pos t → Prop :=
  t.rec (motive := fun t => Pos t → Pos t → Prop)
    (fun _ _ child below u v => match u,v with
    | none, some ⟨i,b⟩ => b = root (child i)
    | some ⟨i,a⟩, some ⟨j,b⟩ => ∃ h : i = j, below j (h ▸ a) b
    | _,_ => False)

noncomputable def strictTree (t : Tree) : Tree :=
  t.rec (motive := fun _ => Tree) (fun k _ _ below => .node k (fun _ => true) below)

/-- An isomorphism respecting all parent-child arcs also respects the
unoriented adjacencies obtained by forgetting their directions. -/
structure RelIso {V W : Type*} (D : V → V → Prop) (E : W → W → Prop) extends V ≃ W where
  maps : ∀ x y, D x y ↔ E (toEquiv x) (toEquiv y)

def Undirected {V : Type*} (D : V → V → Prop) (x y : V) := D x y ∨ D y x

def RelIso.forget {V W : Type*} {D : V → V → Prop} {E : W → W → Prop} (e : RelIso D E) :
    RelIso (Undirected D) (Undirected E) := ⟨e.toEquiv,fun x y => or_congr (e.maps x y) (e.maps y x)⟩

theorem iso_down {a b : Tree} (h : Tree.Iso a b) :
    ∃ e : RelIso (down a) (down b), e.toEquiv (root a) = root b := by
  induction h with
  | @node k l s t u v e hs h ih =>
    choose f hf using ih
    let p := Equiv.sigmaCongr (β₁ := fun i => Pos (u i)) (β₂ := fun j => Pos (v j)) e (fun i => (f i).toEquiv)
    let g := p.optionCongr
    refine ⟨⟨g,?_⟩,rfl⟩
    rintro (_|⟨i,a⟩) (_|⟨j,b⟩)
    · exact Iff.rfl
    · change b = root _ ↔ (f j).toEquiv b = root _
      exact ⟨fun h => (congrArg (f j).toEquiv h).trans (hf j),
        fun h => (f j).toEquiv.injective (h.trans (hf j).symm)⟩
    · exact Iff.rfl
    · change (∃ h : i = j, down (u j) (h ▸ a) b) ↔
        ∃ h : e i = e j, down (v (e j)) (h ▸ (f i).toEquiv a) ((f j).toEquiv b)
      by_cases eq : i = j
      · subst j
        simpa using (f i).maps a b
      · have ne : e i ≠ e j := fun h => eq (e.injective h)
        simp [eq,ne]

end OrientationDeck
