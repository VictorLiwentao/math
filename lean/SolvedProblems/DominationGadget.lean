module

public import SolvedProblems.DominationWorstCase

@[expose] public section

namespace DominationVC
namespace Gadget

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Node {V : Type*} (H : Finset (Finset V)) := Option V ⊕ {e // e ∈ H}

def below {V : Type*} (H : Finset (Finset V)) (p q : Node H) : Prop :=
  Sum.elim (fun x => Sum.elim (fun _ => False)
    (fun e : {e // e ∈ H} => Option.elim x True (fun v => v ∉ e.val)) q)
    (fun _ => False) p

/-- A height-two partial order for the co-bipartite reduction. Its two levels
are the vertices plus one extra point, and the hyperedges. -/
def order {V : Type*} (H : Finset (Finset V)) : PartialOrder (Node H) where
  le x y := x = y ∨ below H x y
  le_refl _ := .inl rfl
  le_trans x y z h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact .inr h
    cases x <;> cases y <;> cases z <;> simp_all [below]
  le_antisymm x y h k := by
    rcases h with rfl | h
    · rfl
    rcases k with h' | k
    · exact h'.symm
    cases x <;> cases y <;> simp_all [below]

def graph {V : Type*} (H : Finset (Finset V)) := @incomparability (Node H) (order H)

theorem adj_iff {V : Type*} (H : Finset (Finset V)) (x y : Node H) :
    (graph H).Adj x y ↔ x ≠ y ∧ ¬below H x y ∧ ¬below H y x := by
  change (x ≠ y ∧ ¬((_ ∨ _) ∧ ¬(_ ∨ _)) ∧ ¬((_ ∨ _) ∧ ¬(_ ∨ _))) ↔ _
  have asymm (u v : Node H) : below H u v → ¬below H v u := by
    cases u <;> cases v <;> simp [below]
  have hxy := asymm x y
  have hyx := asymm y x
  constructor <;> rintro ⟨hne,h₁,h₂⟩ <;> refine ⟨hne,?_,?_⟩ <;> grind

def point {V : Type*} (H : Finset (Finset V)) (v : V) : Node H := .inl (some v)
theorem point_injective {V : Type*} (H : Finset (Finset V)) : Function.Injective (point H) :=
  fun _ _ h => Option.some.inj (Sum.inl.inj h)

def lift (H : Finset (Finset V)) (T : Finset V) : Finset (Node H) := T.image (point H)

def points (H : Finset (Finset V)) (D : Finset (Node H)) : Finset V :=
  Finset.univ.filter fun x => point H x ∈ D

theorem point_mem (H : Finset (Finset V)) (T : Finset V) (x : V) :
    point H x ∈ lift H T ↔ x ∈ T := by
  simp [lift, Finset.mem_image, (point_injective H).eq_iff]

theorem points_lift (H : Finset (Finset V)) (T : Finset V) : points H (lift H T) = T := by
  ext x
  simp [points,point_mem]

theorem lift_points_subset (H : Finset (Finset V)) (D : Finset (Node H)) :
    lift H (points H D) ⊆ D := by
  rintro w hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hx).2

theorem lift_mono (H : Finset (Finset V)) {T U : Finset V} (h : T ⊆ U) : lift H T ⊆ lift H U :=
  Finset.image_subset_image h

theorem same_left {V : Type*} (H : Finset (Finset V)) (u v : Option V) :
    (Sum.inl u : Node H) = .inl v ∨ (graph H).Adj (.inl u) (.inl v) := by
  by_cases h : u = v
  · exact .inl (congrArg Sum.inl h)
  · exact .inr ((adj_iff ..).2 (by cases u <;> cases v <;> simp_all [below]))

theorem same_right {V : Type*} (H : Finset (Finset V)) (e f : {e // e ∈ H}) :
    (.inr e : Node H) = .inr f ∨ (graph H).Adj (.inr e) (.inr f) := by
  by_cases h : e = f
  · exact .inl (congrArg Sum.inr h)
  · exact .inr ((adj_iff ..).2 (by simp [h,below]))

/-- A point-only set dominates exactly when its members hit every hyperedge.
A nonempty family makes hitting it imply that the point side is nonempty. -/
theorem lift_dominates (H : Finset (Finset V)) (hne : H.Nonempty) (T : Finset V) :
    Dominates (graph H) (lift H T) ↔ Hits H T := by
  constructor
  · intro hd e he
    obtain ⟨w,hw,hw'⟩ := hd (.inr ⟨e,he⟩)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x,hx,by simpa [point,adj_iff,below] using hw'⟩
  · intro h w
    cases w with
    | inl v =>
      obtain ⟨e,he⟩ := hne
      obtain ⟨x,hx,_⟩ := h e he
      exact ⟨point H x,(point_mem ..).2 hx,same_left H v (some x)⟩
    | inr e =>
      obtain ⟨x,hx,he⟩ := h e.val e.prop
      exact ⟨point H x,(point_mem ..).2 hx,by simp [point,adj_iff,below,he]⟩

/-- The point-set embedding preserves and reflects minimality. -/
theorem lift_minimal (H : Finset (Finset V)) (hne : H.Nonempty) (T : Finset V) :
    Minimal (Dominates (graph H)) (lift H T) ↔ Minimal (Hits H) T := by
  constructor
  · rintro ⟨hd,hmin⟩
    refine ⟨(lift_dominates _ hne _).1 hd, ?_⟩
    intro U hu hsub x hx
    apply (point_mem _ U x).1
    apply hmin ((lift_dominates _ hne _).2 hu) (lift_mono _ hsub)
    exact (point_mem ..).2 hx
  · rintro ⟨ht,hmin⟩
    refine ⟨(lift_dominates _ hne _).2 ht,?_⟩
    intro D hd hsub
    have heq : lift H (points H D) = D := by
      apply Finset.Subset.antisymm (lift_points_subset ..)
      intro x hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (hsub hx)
      exact (point_mem ..).2 (by simp [points,hx])
    have hp : points H D ⊆ T := fun _ hx => (point_mem ..).1 (hsub (Finset.mem_filter.mp hx).2)
    have hd' : Dominates (graph H) (lift H (points H D)) := by rwa [heq]
    have hh := (lift_dominates H hne (points H D)).1 hd'
    rw [←heq]
    exact lift_mono H (hmin hh hp)

theorem mixed_dominates (H : Finset (Finset V)) (p : Option V) (e : {s // s ∈ H}) :
    Dominates (graph H) ({.inl p,.inr e} : Finset (Node H)) := by
  intro w
  cases w with
  | inl x => exact ⟨.inl p,by simp,same_left _ _ _⟩
  | inr f => exact ⟨.inr e,by simp,same_right _ _ _⟩

/-- Every minimal dominator either encodes a minimal input transversal or is
one point and one hyperedge. Thus there are at most (n+1)m extra outputs. -/
theorem only_mixed_extras (H : Finset (Finset V)) (hne : H.Nonempty)
    {D : Finset (Node H)} (hD : Minimal (Dominates (graph H)) D) :
    (∃ T, Minimal (Hits H) T ∧ D = lift H T) ∨
    ∃ (p : Option V) (e : {s // s ∈ H}), D = {.inl p,.inr e} := by
  have hasLeft : ∃ p : Option V, Sum.inl p ∈ D := by
    obtain ⟨w,hw,hh⟩ := hD.1 (.inl none)
    cases w with
    | inl p => exact ⟨p,hw⟩
    | inr e => simp [adj_iff,below] at hh
  by_cases hasRight : ∃ e : {s // s ∈ H}, Sum.inr e ∈ D
  · obtain ⟨p,hp⟩ := hasLeft
    obtain ⟨e,he⟩ := hasRight
    let M : Finset (Node H) := {.inl p,.inr e}
    have hsub : M ⊆ D := by simpa [M, Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp he
    exact .inr ⟨p,e,Finset.Subset.antisymm (hD.2 (mixed_dominates H p e) hsub) hsub⟩
  · let T := points H D
    have ht : Hits H T := by
      intro e he
      obtain ⟨w,hw,hh⟩ := hD.1 (.inr ⟨e,he⟩)
      cases w with
      | inr f => exact (hasRight ⟨f,hw⟩).elim
      | inl p =>
        cases p with
        | none => simp [adj_iff,below] at hh
        | some x =>
          refine ⟨x,?_,?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
          · simpa [adj_iff,below] using hh
    have eq : D = lift H T := Finset.Subset.antisymm
      (hD.2 ((lift_dominates _ hne _).2 ht) (lift_points_subset ..)) (lift_points_subset ..)
    exact .inl ⟨T,(lift_minimal H hne _).1 (eq ▸ hD),eq⟩

end Gadget
end DominationVC
