module

public import SolvedProblems.OrientationWeights
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace OrientationDeck
open RootedEnumerator Finset MvPolynomial

def AllStrict (t : Tree) : Prop :=
  t.rec (motive := fun _ => Prop) (fun _ s _ below => ∀ i, s i = true ∧ below i)

theorem insertOffset {m : ℕ} (b : ℕ) (i : Fin (m-b)) : b + i.val < m := by omega

def tailIndex {m : ℕ} (b : ℕ) (i : Fin (m-b)) : Fin m := ⟨_,insertOffset b i⟩

theorem sum_tail {R : Type*} [AddCommMonoid R] (m b : ℕ) (f : Fin m → R) :
    (∑ i : Fin m, if b ≤ i.val then f i else 0) = ∑ j : Fin (m-b), f (tailIndex b j) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i h => (⟨i.val-b,by have := (mem_filter.mp h).2; omega⟩ : Fin (m-b)))
    (fun j _ => tailIndex b j) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    simp [tailIndex]
  · intro i h
    apply Fin.ext
    have := (mem_filter.mp h).2
    dsimp [tailIndex]
    omega
  · intro j _
    apply Fin.ext
    simp [tailIndex]
  · intro i h
    congr 1
    apply Fin.ext
    have := (mem_filter.mp h).2
    dsimp [tailIndex]
    omega

theorem weighted_eval {R : Type*} [CommSemiring R] (t : Tree) (st : AllStrict t)
    (a : List R) (b : ℕ) : weighted a.get t b = t.eval (a.drop b) := by
  induction t generalizing b with
  | node k s t ih =>
    rw [weighted_node,sum_tail,Tree.eval]
    let e : Fin (a.length-b) ≃ Fin (a.drop b).length := finCongr (List.length_drop ..).symm
    apply Fintype.sum_equiv e
    intro j
    congr 1
    · simp [tailIndex,List.get_eq_getElem,e]
    · apply Finset.prod_congr rfl
      intro i _
      rw [ih i (st i).2,(st i).1,List.drop_drop]
      congr 2

noncomputable def evaluate {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → R) :
    MvPolynomial (Fin m) ℕ →+* R := eval₂Hom (Nat.castRingHom R) w

theorem evaluate_weight {V R : Type*} [Fintype V] [CommSemiring R] {m : ℕ}
    (w : Fin m → R) (a : V → Fin m) :
    evaluate w (monomial (multiplicities a) 1) = ∏ v, w (a v) := by
  have mon (s : Finset V) :
      (monomial (∑ x ∈ s, Finsupp.single (a x) 1) 1 : MvPolynomial (Fin m) ℕ) =
      ∏ x ∈ s, X (a x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx,Finset.prod_insert hx,← ih]
      simp [X]
  rw [show (monomial (multiplicities a) 1 : MvPolynomial (Fin m) ℕ) = ∏ x, X (a x) from mon _,
    map_prod]
  simp [evaluate]

theorem evaluate_top {R : Type*} [CommSemiring R] (t : Tree) {m : ℕ} (w : Fin m → R) :
    evaluate w (top (down t) m) = weighted w t 0 := by
  classical
  simp only [top,weighted,map_sum,Nat.zero_le,true_and]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Increasing (down t) a <;> simp [h,evaluate_weight]

end OrientationDeck
