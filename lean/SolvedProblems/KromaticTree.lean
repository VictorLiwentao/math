module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace KromaticBridge

abbrev V := Fin 11
def link (x y : V) := (x.val<7 ∧ y.val=x.val+1) ∨ (x=0 ∧ y=8) ∨ (x=3 ∧ y=9) ∨ (x=6 ∧ y=10)
instance (x y : V) : Decidable (link x y) :=
  inferInstanceAs (Decidable ((x.val<7 ∧ y.val=x.val+1) ∨ (x=0 ∧ y=8) ∨ (x=3 ∧ y=9) ∨ (x=6 ∧ y=10)))

theorem no_loop : ∀ x : V, ¬(link x x ∨ link x x) := by decide
def tree : SimpleGraph V where
  Adj x y := link x y ∨ link y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨no_loop⟩

instance (x y : V) : Decidable (tree.Adj x y) := inferInstanceAs (Decidable (link x y ∨ link y x))

def rot : V ≃ V where
  toFun := ![6,7,5,0,1,2,3,4,10,8,9]
  invFun := ![3,4,5,6,7,2,0,1,9,10,8]
  left_inv := by decide
  right_inv := by decide

theorem rotated_root : rot 2=5 := by decide
theorem deleted_iso : ∀ x : V, x≠2 → ∀ y : V, y≠2 → (treeᶜ.Adj (rot x) (rot y) ↔ treeᶜ.Adj x y) := by decide

def onTriangle {U : Type*} (G : SimpleGraph U) (x : U) := ∃ y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

theorem tree_no_triangle : ∀ x y z : V, ¬(tree.Adj x y ∧ tree.Adj y z ∧ tree.Adj z x) := by decide

theorem triangle_map {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (e : G ≃g H) {x} : onTriangle G x → onTriangle H (e x) := by
  rintro ⟨y,z,a,b,c⟩
  exact ⟨_,_,e.map_rel_iff'.mpr a,e.map_rel_iff'.mpr b,e.map_rel_iff'.mpr c⟩

def close (x y : V) := tree.Adj x y ∨ ∃ z : V, tree.Adj x z ∧ tree.Adj z y
instance (x y : V) : Decidable (close x y) :=
  inferInstanceAs (Decidable (tree.Adj x y ∨ ∃ z : V, tree.Adj x z ∧ tree.Adj z y))

theorem close_map (e : tree ≃g tree) {x y} (h : close x y) : close (e x) (e y) := by
  rcases h with h | ⟨z,a,b⟩
  · exact Or.inl (e.map_rel_iff'.mpr h)
  · exact Or.inr ⟨e z,e.map_rel_iff'.mpr a,e.map_rel_iff'.mpr b⟩

def marked (x : V) := Finset.univ.filter (fun y => tree.degree y = 3 ∧ close x y)

theorem marked_map (e : tree ≃g tree) (x : V) : (marked x).map e.toEquiv.toEmbedding = marked (e x) := by
  ext y
  obtain ⟨v,rfl⟩ := e.surjective y
  simp only [Finset.mem_map_equiv,marked,Finset.mem_filter,Finset.mem_univ,true_and,e.degree_eq]
  change (tree.degree (e.symm (e v))=3 ∧ close x (e.symm (e v))) ↔ _
  rw [show e.symm (e v)=v from e.symm_apply_apply v]
  constructor
  · intro h; exact ⟨h.1,close_map e h.2⟩
  · intro h; exact ⟨h.1,by simpa using close_map e.symm h.2⟩

theorem roots_separated (e : tree ≃g tree) : e 2 ≠ 5 := by
  intro root
  have card := congrArg Finset.card (marked_map e 2)
  rw [Finset.card_map,root] at card
  exact (by decide : (marked 2).card ≠ (marked 5).card) card

end KromaticBridge
