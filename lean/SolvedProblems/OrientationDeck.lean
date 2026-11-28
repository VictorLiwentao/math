module

public import SolvedProblems.OrientationRecognition
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace OrientationDeck
open Finset MvPolynomial SimpleGraph

noncomputable def arcSet {V : Type*} [Fintype V] (D : V → V → Prop) : Finset (V × V) := by
  classical exact univ.filter (fun p => D p.1 p.2)

noncomputable def ascents {V : Type*} [Fintype V] (D : V → V → Prop) {m : ℕ} (c : V → Fin m) :=
  ((arcSet D).filter (fun p => c p.1 < c p.2)).card

theorem ascents_exact {V : Type*} [Fintype V] (D : V → V → Prop) {m : ℕ} (c : V → Fin m) :
    ascents D c = (arcSet D).card ↔ Increasing D c := by
  classical
  rw [ascents,card_filter_eq_iff]
  simp only [arcSet,mem_filter,mem_univ,true_and,Prod.forall,Increasing]

noncomputable def orientedFunction {V : Type*} [Fintype V] (G : SimpleGraph V) (D : V → V → Prop)
    (m : ℕ) : Polynomial (MvPolynomial (Fin m) ℕ) := by
  classical
  exact ∑ c : V → Fin m, if (∀ x y, G.Adj x y → c x ≠ c y) then
    Polynomial.monomial (ascents D c) (MvPolynomial.monomial (multiplicities c) 1) else 0

theorem size_arcs {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop} (ori : Orients G D) :
    (arcSet D).card = Nat.card G.edgeSet := by
  classical
  rw [← arc_count ori]
  change _ = Nat.card {p : V × V // D p.1 p.2}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

/-- The coefficient [t^(n-1)] in the question counts all strict colorings
because every orientation has exactly one arc per underlying edge. -/
theorem highest {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (ori : Orients G D) (m : ℕ) :
    (orientedFunction G D m).coeff (Nat.card G.edgeSet) = top D m := by
  classical
  rw [← size_arcs ori]
  simp only [orientedFunction,top,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro c _
  have proper (h : Increasing D c) : ∀ x y, G.Adj x y → c x ≠ c y := by
    intro x y e
    rcases (ori.1 x y).mp e with e | e
    · exact (h _ _ e).ne
    · exact (h _ _ e).ne.symm
  by_cases inc : Increasing D c
  · rw [ite_eq_left (proper inc),ite_eq_left inc,(ascents_exact D c).mpr inc]
    simp
  · have ne := mt (ascents_exact D c).mp inc
    rw [ite_eq_right inc]
    by_cases ok : ∀ x y, G.Adj x y → c x ≠ c y
    · rw [ite_eq_left ok,Polynomial.coeff_monomial,ite_eq_right ne]
    · rw [ite_eq_right ok,Polynomial.coeff_zero]

theorem top_degree {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (tree : G.IsTree) (ori : Orients G D) (m : ℕ) :
    (orientedFunction G D m).coeff (Fintype.card V - 1) = top D m := by
  have card := (isTree_iff_connected_and_card.mp tree).2
  rw [@Nat.card_eq_fintype_card V _] at card
  rw [← card,Nat.add_sub_cancel,highest ori]

theorem above_vanishes {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (ori : Orients G D) (m n : ℕ) (large : Nat.card G.edgeSet < n) :
    (orientedFunction G D m).coeff n = 0 := by
  classical
  rw [← size_arcs ori] at large
  simp only [orientedFunction,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro c _
  have less : ascents D c < n := lt_of_le_of_lt (card_filter_le ..) large
  split <;> simp [Polynomial.coeff_monomial,less.ne]

def functions {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Set ((m : ℕ) → Polynomial (MvPolynomial (Fin m) ℕ)) :=
  {F | ∃ D, Orients G D ∧ F = orientedFunction G D}

theorem size_mono {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (gt : G.IsTree) (sub : functions G ⊆ functions H) : Nat.card G.edgeSet ≤ Nat.card H.edgeSet := by
  classical
  obtain ⟨r⟩ := gt.connected.nonempty
  let D := outward G r
  obtain ⟨E,eo,eq⟩ := sub (show orientedFunction G D ∈ functions G from ⟨D,outward_orients gt r,rfl⟩)
  have rise : ∀ x y, D x y → G.dist x r < G.dist y r := fun _ _ e => e.2
  obtain ⟨m,p,nz⟩ := ranked_nonzero _ rise
  by_contra! lt
  have zero := above_vanishes eo m _ lt
  rw [← congrFun eq m,highest (outward_orients gt r)] at zero
  change top D m = 0 at zero
  exact nz ((congrArg (fun F : MvPolynomial (Fin m) ℕ => F.coeff p) zero).trans (by rfl))

/-- The original deck of orientation functions determines the undirected
tree. Sets of distinct functions already suffice; multiplicities are unused. -/
theorem full_deck {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (gt : G.IsTree) (ht : H.IsTree) (eq : functions G = functions H) : Nonempty (G ≃g H) := by
  have cards := le_antisymm (size_mono G H gt eq.le) (size_mono H G ht eq.ge)
  apply reconstruction G H gt ht
  rintro F ⟨D,ori,rfl⟩
  have mem : orientedFunction G D ∈ functions H := eq ▸ ⟨D,ori,rfl⟩
  obtain ⟨E,eo,h⟩ := mem
  refine ⟨E,eo,funext fun m => ?_⟩
  rw [← highest ori,← highest eo,cards,congrFun h]

end OrientationDeck
