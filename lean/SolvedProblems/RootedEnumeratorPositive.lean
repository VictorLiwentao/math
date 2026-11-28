module

public import SolvedProblems.RootedEnumeratorAlphabet

@[expose] public section

namespace RootedEnumerator

/-- Assigning all alphabet variables the value one counts the feasible colorings.
One level per vertex always suffices, even when every edge is strict. -/
theorem positive_ones (t : Tree) (m : ℕ) (hm : t.size ≤ m) :
    0 < t.eval (List.replicate m (1 : ℕ)) := by
  induction t generalizing m with
  | node k s t ih =>
    cases m with
    | zero => exact False.elim ((Tree.size_pos _).not_ge hm)
    | succ m =>
      rw [List.replicate_succ,Tree.eval_cons]
      apply Nat.add_pos_left
      rw [one_mul]
      apply Nat.pos_of_ne_zero
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      have small := (Tree.child_lt k s t j).trans_le hm
      cases h : s j
      · simpa [List.replicate_succ] using (ih j (m+1) small.le).ne'
      · simpa using (ih j m (Nat.le_of_lt_succ small)).ne'

theorem complex_ones (t : Tree) (m : ℕ) :
    t.eval (List.replicate m (1 : ℂ)) = ((t.eval (List.replicate m (1 : ℕ)) : ℕ) : ℂ) := by
  simpa using t.eval_map (Nat.castRingHom ℂ) (List.replicate m (1 : ℕ))

theorem complex_ones_ne (t : Tree) (m : ℕ) (hm : t.size ≤ m) : t.eval (List.replicate m (1 : ℂ)) ≠ 0 := by
  rw [complex_ones]
  exact Nat.cast_ne_zero.mpr (positive_ones t m hm).ne'

theorem branch_ne_zero (b : Bool) (t : Tree) : branchFunction b t ≠ 0 := by
  intro he
  have h := congrFun (congrArg Subtype.val he) (0,List.replicate t.size 1)
  change t.eval (if b then _ else 0 :: _) = 0 at h
  cases b <;> simp [Tree.eval_drop_zero,complex_ones_ne t t.size le_rfl] at h

/-- The value of a weakly attached child depends on the newly prepended variable. -/
theorem weak_varies (t : Tree) : ∃ a : List ℂ, (branchFunction false t).val (1,a) ≠
    (branchFunction false t).val (0,a) := by
  cases t with
  | node k s t =>
    let m := (Tree.node k s t).size
    let a := List.replicate m (1 : ℂ)
    refine ⟨a,?_⟩
    change (Tree.node k s t).eval (1 :: a) ≠ (Tree.node k s t).eval (0 :: a)
    rw [Tree.eval_drop_zero,Tree.eval_cons,one_mul]
    intro he
    have hz := add_eq_right.mp he
    apply (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)) hz
    have hlt := Tree.child_lt k s t i
    cases hi : s i
    · exact complex_ones_ne (t i) (m+1) (by omega)
    · exact complex_ones_ne (t i) m hlt.le

/-- The same edge flag is necessary for two branch functions to agree up to
a nonzero scalar. Setting the distinguished variable to zero recovers the
ordinary tree enumerators. -/
theorem proportional_branches (s t : Bool) (x y : Tree) (c : ℂ) (hc : c ≠ 0)
    (h : branchFunction s x = algebraMap ℂ AlphabetRing c * branchFunction t y) :
    s = t ∧ ∀ a : List ℂ, x.eval a = c * y.eval a := by
  have eq (z : ℂ) (a : List ℂ) : x.eval (if s then a else z :: a) =
      c * y.eval (if t then a else z :: a) := congrFun (congrArg Subtype.val h) (z,a)
  refine ⟨?_,?_⟩
  · cases s <;> cases t
    · rfl
    · obtain ⟨a,ha⟩ := weak_varies x
      exact False.elim (ha ((eq 1 a).trans (eq 0 a).symm))
    · obtain ⟨a,ha⟩ := weak_varies y
      exact False.elim (ha (mul_left_cancel₀ hc ((eq 1 a).symm.trans (eq 0 a))))
    · rfl
  · intro a
    cases s <;> cases t <;> simpa [Tree.eval_drop_zero] using eq 0 a

end RootedEnumerator
