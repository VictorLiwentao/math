module

public import SolvedProblems.OrientationUnfold
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

noncomputable section
namespace OrientationDeck
open SimpleGraph

def Orients {V : Type*} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ x y, G.Adj x y ↔ D x y ∨ D y x) ∧ ∀ x y, D x y → ¬ D y x

def Arc {V : Type*} (D : V → V → Prop) := {p : V × V // D p.1 p.2}

theorem arc_count {V : Type*} {G : SimpleGraph V} {D : V → V → Prop} (ori : Orients G D) :
    Nat.card (Arc D) = Nat.card G.edgeSet := by
  let f (p : Arc D) : G.edgeSet := ⟨s(p.val.1,p.val.2),(ori.1 _ _).mpr (Or.inl p.property)⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨c,d⟩,cd⟩ eq
    obtain (⟨rfl,rfl⟩|⟨rfl,rfl⟩) := Sym2.eq_iff.mp (congrArg Subtype.val eq)
    · rfl
    · exact False.elim (ori.2 _ _ ab cd)
  · rintro ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      rcases (ori.1 x y).mp hz with h | h
      · exact ⟨⟨(x,y),h⟩,rfl⟩
      · exact ⟨⟨(y,x),h⟩,Subtype.ext (Sym2.eq_swap ..)⟩

/-- The n−1 edges leave exactly one incoming arc at each nonsource when
there is only one source. -/
theorem unique_parent {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    {D : V → V → Prop} (ori : Orients G D) {r : V} (src : Source D r)
    (only : ∀ v, Source D v → v = r) : LeftUnique D := by
  classical
  let : Fintype (Arc D) := inferInstanceAs (Fintype {p : V × V // D p.1 p.2})
  let f (z : Arc D) : {v // v ≠ r} := ⟨z.val.2,fun eq => src z.val.1 (eq ▸ z.property)⟩
  have surj : Function.Surjective f := by
    rintro ⟨v,ne⟩
    have ns : ¬Source D v := fun h => ne (only v h)
    obtain ⟨u,h⟩ := not_forall.mp ns
    exact ⟨⟨(u,v),Classical.not_not.mp h⟩,rfl⟩
  have size := (isTree_iff_connected_and_card.mp tree).2
  rw [← arc_count ori,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  have count : Fintype.card (Arc D) = Fintype.card {v : V // v ≠ r} := by
    rw [Fintype.card_subtype_compl]
    simp [size.symm]
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,count⟩).1
  intro u v w uw vw
  have e := inj (a₁ := (⟨(u,w),uw⟩ : Arc D)) (a₂ := ⟨(v,w),vw⟩) rfl
  exact congrArg (fun p : Arc D => p.val.1) e

def outward {V : Type*} (G : SimpleGraph V) (r x y : V) := G.Adj x y ∧ G.dist x r < G.dist y r

theorem outward_orients {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) (r : V) :
    Orients G (outward G r) := by
  refine ⟨fun x y => ⟨fun adj => ?_,fun h => h.elim (fun h => h.1) (fun h => h.1.symm)⟩,
    fun _ _ h rev => h.2.not_gt rev.2⟩
  have ne := tree.dist_ne_of_adj r adj
  rw [G.dist_comm (u := r) (v := x),G.dist_comm (u := r) (v := y)] at ne
  rcases ne.lt_or_gt with lt | gt
  · exact Or.inl ⟨adj,lt⟩
  · exact Or.inr ⟨adj.symm,gt⟩

theorem outward_only {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) (r v : V)
    (source : Source (outward G r) v) : v = r := by
  obtain ⟨w,hw⟩ := (tree.connected v r).exists_walk_length_eq_dist
  cases w with
  | nil => rfl
  | @cons x y _ xy p =>
    exact False.elim (source y ⟨xy.symm,by
      have le := G.dist_le p
      rw [← hw,SimpleGraph.Walk.length_cons]
      omega⟩)

end OrientationDeck
