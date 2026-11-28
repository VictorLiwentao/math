module

public import SolvedProblems.OrientationPositions
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace OrientationDeck
open RootedEnumerator Finset

def assignEquiv {k : ℕ} {s : Fin k → Bool} {t : Fin k → Tree} (A : Type*) :
    (Pos (.node k s t) → A) ≃ A × ((j : Fin k) → Pos (t j) → A) where
  toFun f := (f none,fun j x => f (some ⟨j,x⟩))
  invFun z := fun p => match p with | none => z.1 | some ⟨i,x⟩ => z.2 i x
  left_inv f := by funext x; cases x <;> rfl
  right_inv _ := rfl

theorem inc_node {k m : ℕ} {s : Fin k → Bool} {t : Fin k → Tree}
    (a : Fin m) (f : (j : Fin k) → Pos (t j) → Fin m) :
    Increasing (down (.node k s t)) ((assignEquiv _).symm (a,f)) ↔
      ∀ j, a < f j (root (t j)) ∧ Increasing (down (t j)) (f j) := by
  constructor
  · intro h j
    exact ⟨h none (some ⟨j,root (t j)⟩) rfl,fun x y e => h (some ⟨j,x⟩) (some ⟨j,y⟩) ⟨rfl,e⟩⟩
  · intro h x y e
    cases x with
    | none => cases y with
      | none => exact False.elim e
      | some p => rcases p with ⟨j,y⟩; change y = root (t j) at e; subst y; exact (h j).1
    | some p => cases y with
      | none => exact False.elim e
      | some q =>
        rcases p with ⟨i,x⟩
        rcases q with ⟨j,y⟩
        obtain ⟨rfl,xy⟩ := e
        exact (h i).2 _ _ xy

noncomputable def weighted {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → R)
    (t : Tree) (b : ℕ) : R := by
  classical
  exact ∑ f : Pos t → Fin m, if b ≤ (f (root t)).val ∧ Increasing (down t) f then
    ∏ x, w (f x) else 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem weighted_node {R : Type*} [CommSemiring R] {m k : ℕ} (w : Fin m → R)
    (s : Fin k → Bool) (t : Fin k → Tree) (b : ℕ) :
    weighted w (.node k s t) b = ∑ i : Fin m, if b ≤ i.val then
      w i * ∏ j, weighted w (t j) (i.val+1) else 0 := by
  classical
  unfold weighted
  rw [← (assignEquiv (s := s) (t := t) (Fin m)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases bi : b ≤ i.val
  · rw [ite_eq_left bi,Finset.prod_univ_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [inc_node]
    change (if b ≤ i.val ∧ _ then _ else _) = _
    by_cases ok : ∀ j, i < f j (root (t j)) ∧ Increasing (down (t j)) (f j)
    · simp only [bi,ok,and_self]
      simp only [show ∀ j, i.val+1 ≤ (f j (root (t j))).val from fun j => (ok j).1,
        and_self,ite_true]
      simp only [implies_true, and_self, ite_true]
      change (∏ x : Option ((j : Fin k) × Pos (t j)), w ((assignEquiv (s := s) (t := t) _).symm (i,f) x)) = _
      rw [Fintype.prod_option,Fintype.prod_sigma]
      rfl
    · simp only [ok,and_false,ite_false]
      obtain ⟨j,hj⟩ := not_forall.mp ok
      have hj' : ¬(i.val + 1 ≤ (f j (root (t j))).val ∧ Increasing (down (t j)) (f j)) := hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj'),mul_zero]
  · rw [ite_eq_right bi]
    apply Finset.sum_eq_zero
    intro f _
    change (if b ≤ i.val ∧ _ then _ else _) = _
    simp [bi]

end OrientationDeck
