module

public import Mathlib.Order.WellFounded
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.List.Pairwise

@[expose] public section

namespace OrderedChoiceRank
universe u

def WellOrderable (X : Type*) : Prop := ∃ r : X → X → Prop, IsWellOrder X r

def LinearToWell : Prop := ∀ {X : Type u} (r : X → X → Prop),
  IsStrictTotalOrder X r → WellOrderable X

/-- The indexed union form of the union theorem. The members may overlap. -/
def UnionPrinciple : Prop := ∀ {X I : Type u} (family : I → Set X),
  WellOrderable I → (∀ i, WellOrderable (family i)) → WellOrderable (⋃ i, family i : Set X)

theorem pullWell {X Y : Type*} (f : X → Y) (hf : Function.Injective f)
    (h : WellOrderable Y) : WellOrderable X := by
  obtain ⟨r,hr⟩ := h
  exact ⟨_,hf.isWellOrder r⟩

theorem unionCover {X I : Type u} (ut : UnionPrinciple.{u}) (S : Set X) (F : I → Set X)
    (cover : ∀ x ∈ S, ∃ i, x ∈ F i) (wi : WellOrderable I) (wf : ∀ i, WellOrderable (F i)) :
    WellOrderable S := by
  apply pullWell (Y := (⋃ i, F i : Set X)) (fun x => ⟨x.val, Set.mem_iUnion.mpr (cover _ x.property)⟩)
  · intro a b e
    exact Subtype.ext (congrArg (fun z : (⋃ i, F i : Set X) => z.val) e)
  · exact ut F wi wf

section
variable {X : Type u} [PartialOrder X]

def Incomp (a b : X) : Prop := ¬a ≤ b ∧ ¬ b ≤ a

theorem incompSymm {a b : X} (h : Incomp a b) : Incomp b a := ⟨h.2,h.1⟩

inductive Reach (a : X) : ℕ → X → Prop where
  | root : Reach a 0 a
  | step {n b c} : Reach a n b → Incomp b c → Reach a (n+1) c

def Joined (a b : X) : Prop := ∃ n, Reach a n b

theorem joinedEdge {a b : X} (h : Incomp a b) : Joined a b := ⟨1,.step .root h⟩

theorem joinedTrans {a b c : X} (h : Joined a b) (j : Joined b c) : Joined a c := by
  obtain ⟨_,j⟩ := j
  induction j with
  | root => exact h
  | step _ edge ih =>
    obtain ⟨n,path⟩ := ih
    exact ⟨n+1,.step path edge⟩

theorem joinedSymm {a b : X} (h : Joined a b) : Joined b a := by
  obtain ⟨_,path⟩ := h
  induction path with
  | root => exact ⟨0,.root⟩
  | step _ edge ih => exact joinedTrans (joinedEdge (incompSymm edge)) ih

def components (X : Type u) [PartialOrder X] : Setoid X where
  r := Joined
  iseqv := ⟨fun _ => ⟨0,.root⟩,joinedSymm,joinedTrans⟩

abbrev Comp (X : Type u) [PartialOrder X] := Quotient (components X)

def part (x : X) : Comp X := Quotient.mk _ x

theorem partEq {a b : X} : part a = part b ↔ Joined a b := Quotient.eq

theorem orientAlong {a b c : X} (before : a < b) (sep : ¬ Joined a b) (walk : Joined b c) :
    a < c := by
  classical
  obtain ⟨_,p⟩ := walk
  induction p with
  | root => exact before
  | @step n b' c path edge ih =>
    have apart : ¬ Joined a c := fun hc =>
      sep (joinedTrans hc (joinedSymm ⟨_,.step path edge⟩))
    by_cases h : a ≤ c
    · exact lt_of_le_of_ne h (fun eq => apart (eq ▸ ⟨0,.root⟩))
    · have back : c ≤ a := by
        by_contra hn
        exact apart (joinedEdge ⟨h,hn⟩)
      exact False.elim (edge.2 (le_trans back (le_of_lt ih)))

def Before (c d : Comp X) : Prop := ∀ a b, part a = c → part b = d → a < b

theorem uniformBefore {a b : X} (sep : part a ≠ part b) (lt : a < b) : Before (part a) (part b) := by
  intro x y ex ey
  have diff : ¬ Joined a b := fun j => sep (partEq.mpr j)
  have ay := orientAlong lt diff (partEq.mp ey.symm)
  by_contra hn
  have apart : ¬ Joined x y := fun j => sep (ex.symm.trans ((partEq.mpr j).trans ey))
  have yx : y < x := by
    by_cases le : y ≤ x
    · exact lt_of_le_of_ne le (fun e => apart (e ▸ ⟨0,.root⟩))
    · have xy : x ≤ y := by
        by_contra q
        exact apart (joinedEdge ⟨q,le⟩)
      exact False.elim (hn (lt_of_le_of_ne xy (fun e => apart (e ▸ ⟨0,.root⟩))))
  exact (not_lt_of_ge ay.le) (orientAlong yx (fun j => apart (joinedSymm j)) (partEq.mp ex))

theorem componentStrict : IsStrictTotalOrder (Comp X) Before where
  irrefl c cc := by
    obtain ⟨a,eq⟩ := Quotient.exists_rep c
    exact lt_irrefl a (cc a a eq eq)
  trans c d e cd de a b ha hb := by
    obtain ⟨z,hz⟩ := Quotient.exists_rep d
    exact lt_trans (cd a z ha hz) (de z b hz hb)
  trichotomous c d hcd hdc := by
    classical
    by_contra sep
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    obtain ⟨b,rfl⟩ := Quotient.exists_rep d
    change part a ≠ part b at sep
    have ne : a ≠ b := fun h => sep (congrArg part h)
    by_cases h : a ≤ b
    · exact hcd (uniformBefore sep (lt_of_le_of_ne h ne))
    · by_cases j : b ≤ a
      · exact hdc (uniformBefore (Ne.symm sep) (lt_of_le_of_ne j ne.symm))
      · exact sep (partEq.mpr (joinedEdge ⟨h,j⟩))

theorem wellOfNeighborhoods (lw : LinearToWell.{u}) (ut : UnionPrinciple.{u})
    (neighbors : ∀ a : X, WellOrderable {b : X | Incomp a b}) : WellOrderable X := by
  classical
  have layers (a : X) (n : ℕ) : WellOrderable {x : X | Reach a n x} := by
    induction n with
    | zero =>
      apply pullWell (Y := ℕ) (fun _ => 0)
      · rintro ⟨x,hx⟩ ⟨y,hy⟩ _
        cases hx
        cases hy
        rfl
      · exact ⟨(· < ·),inferInstance⟩
    | succ n ih =>
      let family (i : {x : X | Reach a n x}) : Set X := {y | Incomp i.val y}
      apply unionCover ut _ family _ ih (fun i => neighbors i.val)
      intro y hy
      cases hy with
      | step p edge => exact ⟨⟨_,p⟩,edge⟩
  have each (c : Comp X) : WellOrderable {x : X | part x = c} := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    let family (n : ULift.{u} ℕ) : Set X := {x | Reach a n.down x}
    apply unionCover ut _ family _ (pullWell ULift.down ULift.down_injective ⟨(· < ·),inferInstance⟩)
      (fun n => layers a n.down)
    intro x hx
    obtain ⟨n,p⟩ := joinedSymm (partEq.mp hx)
    exact ⟨⟨n⟩,p⟩
  have all := unionCover ut (Set.univ : Set X) (fun c => {x : X | part x = c})
    (fun x _ => ⟨part x,rfl⟩) (lw Before componentStrict) each
  exact pullWell (fun x : X => (⟨x,Set.mem_univ x⟩ : (Set.univ : Set X)))
    (fun _ _ h => congrArg Subtype.val h) all

abbrev Node (X : Type u) [PartialOrder X] := {s : List X // s.Pairwise Incomp}
def Child (t s : Node X) : Prop := ∃ x, t.val = x :: s.val

/-- All positions compatible with the current finite antichain. -/
abbrev Candidates (s : Node X) := {x : X // ∀ y ∈ s.val, Incomp x y}

theorem wellOrderableOfAntichainTree (lw : LinearToWell.{u}) (ut : UnionPrinciple.{u})
    (wf : WellFounded (Child (X := X))) : WellOrderable X := by
  have aux (s : Node X) : WellOrderable (Candidates s) := by
    induction s using wf.induction with
    | h s ih =>
      apply wellOfNeighborhoods lw ut
      intro a
      let t : Node X := ⟨a.val :: s.val,List.pairwise_cons.mpr ⟨a.property,s.property⟩⟩
      have ht := ih t ⟨a.val,rfl⟩
      let f (b : {b : Candidates s | Incomp a b}) : Candidates t := ⟨b.val.val, by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact incompSymm b.property
        · exact b.val.property _ h⟩
      apply pullWell f _ ht
      intro b c e
      exact Subtype.ext (Subtype.ext (congrArg (fun z : Candidates t => z.val) e))
  let root : Node X := ⟨[],List.Pairwise.nil⟩
  exact pullWell (fun x : X => (⟨x,by simp [root]⟩ : Candidates root))
    (fun _ _ e => congrArg Subtype.val e) (aux root)
end
end OrderedChoiceRank
