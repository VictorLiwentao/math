module

public import SolvedProblems.RootedEnumerator
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace RootedEnumerator

namespace Tree

/-- A placement records the position of every vertex, beginning at the root.
The child's permitted subalphabet starts at its parent's position for a weak
edge, and at the following position for a strict edge. -/
def Placement {R : Type*} (x : Tree) : List R → Type :=
  x.rec (motive := fun _ => List R → Type) (fun k s _ child a =>
    (i : Fin a.length) × ((j : Fin k) → child j (a.drop (i.val + (s j).toNat))))

noncomputable instance placementFintype {R : Type*} (t : Tree) (a : List R) : Fintype (Placement t a) := by
  induction t generalizing a with
  | node k s t ih =>
    let _ (i : Fin a.length) (j : Fin k) := ih j (a.drop (i.val + (s j).toNat))
    change Fintype ((i : Fin a.length) × ((j : Fin k) → Placement (t j) (a.drop (i.val + (s j).toNat))))
    infer_instance

noncomputable def weight {R : Type*} [CommSemiring R] (x : Tree) : (a : List R) → Placement x a → R :=
  x.rec (motive := fun t => (a : List R) → Placement t a → R) (fun _ s _ child a p =>
    a.get p.1 * ∏ j, child j (a.drop (p.1.val + (s j).toNat)) (p.2 j))

theorem sum_placements {R : Type*} [CommSemiring R] (t : Tree) (a : List R) :
    t.eval a = ∑ p : Placement t a, weight t a p := by
  induction t generalizing a with
  | node k s t ih =>
    let f (i : Fin a.length) (j : Fin k) := (t j).Placement (a.drop (i.val + (s j).toNat))
    change ∑ i : Fin _, a[i] * ∏ j, (t j).eval (a.drop (i.val + (s j).toNat)) =
      ∑ p : (i : Fin a.length) × ((j : Fin k) → f i j), a[p.1] * ∏ j, weight (t j) _ (p.2 j)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ih,Fintype.prod_sum,Finset.mul_sum]
    congr 1

end Tree

noncomputable def forestEnumerator {k : ℕ} (f : Fin k → Tree) (m : ℕ) : MvPolynomial (Fin m) ℕ :=
  ∏ i, enumerator (f i) m

/-- Equality of the forest enumerators identifies all trees with multiplicity,
including the empty forest. Adjoining a common root by strict edges reduces the
claim to rooted-tree reconstruction. -/
theorem forest_reconstruction {k l : ℕ} (f : Fin k → Tree) (g : Fin l → Tree) :
    (∀ m, forestEnumerator f m = forestEnumerator g m) ↔ ∃ e : Fin k ≃ Fin l, ∀ i, Tree.Iso (f i) (g (e i)) := by
  constructor
  · intro he
    have hf (a : List ℂ) : ∏ i, (f i).eval a = ∏ j, (g j).eval a := by
      have h := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom ℂ) a.get) (he a.length)
      simpa only [forestEnumerator,map_prod,specialize] using h
    have iso : Tree.Iso (Tree.node k (fun _ => true) f) (Tree.node l (fun _ => true) g) := by
      apply iso_of_proportional _ _ 1 one_ne_zero
      intro a
      rw [one_mul]
      induction a with
      | nil => simp
      | cons z a ih => simp [Tree.eval_cons,ih,hf]
    cases iso with
    | node e _ sub => exact ⟨e,sub⟩
  · rintro ⟨e,he⟩ m
    exact Fintype.prod_equiv e _ _ fun i => (he i).eval_eq _

end RootedEnumerator
