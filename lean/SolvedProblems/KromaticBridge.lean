module

public import SolvedProblems.KromaticTree
public import SolvedProblems.KromaticExpansion

@[expose] public section
namespace KromaticBridge

/-- m+3 clique vertices in the complement attach to the tree by a single
bridge. Before complementation this deletes one edge of a join. -/
def familyGraph (m : ℕ) (u : V) := nearGraph treeᶜ (⊥ : SimpleGraph (Fin (m+3))) u 0

theorem ex_ll {m u} (x y : V) :
    (familyGraph m u)ᶜ.Adj (.inl x) (.inl y) ↔ tree.Adj x y := by
  change ((Sum.inl x : V⊕Fin (m+3)) ≠ .inl y ∧ ¬treeᶜ.Adj x y) ↔ _
  by_cases h : x=y
  · subst y; simp
  · simp [SimpleGraph.compl_adj,h]

theorem ex_rr {m u} (x y : Fin (m+3)) :
    (familyGraph m u)ᶜ.Adj (.inr x) (.inr y) ↔ x≠y := by
  change ((Sum.inr x : V⊕Fin (m+3)) ≠ .inr y ∧ ¬(⊥ : SimpleGraph (Fin (m+3))).Adj x y) ↔ _
  simp

theorem ex_lr {m u} (x : V) (y : Fin (m+3)) :
    (familyGraph m u)ᶜ.Adj (.inl x) (.inr y) ↔ x=u ∧ y=0 := by
  change ((Sum.inl x : V⊕Fin (m+3)) ≠ .inr y ∧ ¬(x≠u ∨ y≠0)) ↔ _
  simp
theorem ex_rl {m u} (y : Fin (m+3)) (x : V) :
    (familyGraph m u)ᶜ.Adj (.inr y) (.inl x) ↔ x=u ∧ y=0 :=
  ((familyGraph m u)ᶜ.adj_comm _ _).trans (ex_lr _ _)

theorem tree_side {m u} (x : V) : ¬onTriangle (familyGraph m u)ᶜ (.inl x) := by
  rintro ⟨(a|a),(b|b),h1,h2,h3⟩ <;> simp only [ex_ll,ex_rr,ex_lr,ex_rl] at h1 h2 h3
  · exact tree_no_triangle _ _ _ ⟨h1,h2,h3⟩
  · exact (tree.ne_of_adj h1) (h3.1.trans h2.1.symm)
  · exact (tree.ne_of_adj h3) (h2.1.trans h1.1.symm)
  · exact h2 (h1.2.trans h3.2.symm)

theorem clique_side {m u} (x : Fin (m+3)) : onTriangle (familyGraph m u)ᶜ (.inr x) := by
  let a : Fin (m+3) := ⟨0,by omega⟩
  let b : Fin (m+3) := ⟨1,by omega⟩
  let c : Fin (m+3) := ⟨2,by omega⟩
  have ab : a≠b := by simp [a,b]
  have bc : b≠c := by simp [b,c]
  have ca : c≠a := by simp [c,a]
  have make (i j : Fin (m+3)) (xi : x≠i) (ij : i≠j) (jx : j≠x) : onTriangle (familyGraph m u)ᶜ (.inr x) :=
    ⟨.inr i,.inr j,(ex_rr _ _).mpr xi,(ex_rr _ _).mpr ij,(ex_rr _ _).mpr jx⟩
  by_cases xa : x=a
  · subst x; exact make b c ab bc ca
  by_cases xb : x=b
  · subst x; exact make c a bc ca ab
  exact make a b xa ab (Ne.symm xb)

theorem map_tree {m u u'} (e : (familyGraph m u)ᶜ ≃g (familyGraph m u')ᶜ) (x : V) :
    ∃ y : V, e (.inl x)=.inl y := by
  cases eq : e (.inl x) with
  | inl y => exact ⟨y,rfl⟩
  | inr y =>
    have t : onTriangle (familyGraph m u')ᶜ (e (.inl x)) := eq ▸ clique_side y
    exact False.elim (tree_side x (by simpa using triangle_map e.symm t))

theorem force_root {m u u'} (e : (familyGraph m u)ᶜ ≃g (familyGraph m u')ᶜ) :
    ∃ t : tree ≃g tree, t u=u' := by
  classical
  choose f eq using map_tree e
  have inject : Function.Injective f := by
    intro x y h
    exact Sum.inl.inj (e.injective ((eq x).trans ((congrArg Sum.inl h).trans (eq y).symm)))
  have surj : Function.Surjective f := Finite.surjective_of_injective inject
  let t : tree ≃g tree :=
    { toEquiv := Equiv.ofBijective f ⟨inject,surj⟩
      map_rel_iff' := by
        intro x y
        change tree.Adj (f x) (f y) ↔ tree.Adj x y
        rw [← ex_ll (m := m) (u := u'),← ex_ll (m := m) (u := u) x y, ←eq, ←eq]
        exact e.map_rel_iff' }
  have bridge := e.map_rel_iff'.mpr ((ex_lr (m := m) (u := u) u 0).mpr ⟨rfl,rfl⟩)
  change (familyGraph m u')ᶜ.Adj (e (.inl u)) (e (.inr 0)) at bridge
  rw [eq] at bridge
  cases ev : e (.inr 0) with
  | inl y =>
    obtain ⟨z,fz⟩ := surj y
    have bad := e.injective ((eq z).trans ((congrArg Sum.inl fz).trans ev.symm))
    cases bad
  | inr y =>
    rw [ev] at bridge
    exact ⟨t,((ex_lr _ _).mp bridge).1⟩

theorem different (m : ℕ) : IsEmpty (familyGraph m 2 ≃g familyGraph m 5) := by
  refine ⟨fun e => ?_⟩
  let c : (familyGraph m 2)ᶜ ≃g (familyGraph m 5)ᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro x y
        change ((e x ≠ e y) ∧ ¬(familyGraph m 5).Adj (e x) (e y)) ↔ _
        exact and_congr (not_congr e.injective.eq_iff) (not_congr e.map_rel_iff') }
  obtain ⟨t,root⟩ := force_root c
  exact roots_separated t root

/-- Nonisomorphic graphs on every order m+14 have the same Kromatic
symmetric function, coefficient by coefficient in every finite alphabet. -/
theorem construction (m : ℕ) : IsEmpty (familyGraph m 2 ≃g familyGraph m 5) ∧
    ∀ k (w : Fin k → ℕ), kromatic (familyGraph m 2) w = kromatic (familyGraph m 5) w := by
  refine ⟨different m,fun k w => ?_⟩
  simpa only [rotated_root,familyGraph] using
    equal_of_deletions treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 2 0 rot deleted_iso w

/-- All five classes of the deletion-contraction expansion agree for
the two graphs at each monomial. -/
theorem five_matching_terms (m k : ℕ) (w : Fin k→ℕ) (i : Fin 5) :
    Nat.card (TermPalette treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 2 0 w i) =
    Nat.card (TermPalette treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 5 0 w i) := by
  simpa only [rotated_root] using
    match_terms treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 2 0 rot deleted_iso w i

end KromaticBridge
