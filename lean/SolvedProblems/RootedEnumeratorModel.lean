module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace RootedEnumerator

/-- A finite rooted tree with a strict/weak flag on each edge. The temporary
index of each child is forgotten by decorated isomorphism. -/
inductive Tree where
  | node (k : ℕ) (strict : Fin k → Bool) (child : Fin k → Tree)

namespace Tree

def size : Tree → ℕ
  | .node _ _ child => (∑ i, (child i).size) + 1

theorem size_pos (t : Tree) : 0 < t.size := by cases t; simp [size]

theorem child_lt (k : ℕ) (s : Fin k → Bool) (t : Fin k → Tree) (i : Fin k) :
    (t i).size < (node k s t).size := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (t j).size)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [size]
  omega

/-- Weighted sum of all increasing vertex assignments to the positions in the
alphabet. A weak child may reuse the root position. A strict child must advance. -/
def eval {R : Type*} [CommSemiring R] : Tree → List R → R
  | .node _ s t, a => ∑ i : Fin a.length, a[i.val]'i.isLt * ∏ j, (t j).eval (a.drop (i.val + (s j).toNat))

@[simp] theorem eval_nil {R : Type*} [CommSemiring R] (t : Tree) : t.eval ([] : List R) = 0 := by
  cases t
  simp [eval]

theorem eval_cons {R : Type*} [CommSemiring R] (k : ℕ) (s : Fin k → Bool) (t : Fin k → Tree) (z : R) (a : List R) :
    (node k s t).eval (z :: a) = z * (∏ j, (t j).eval (if s j then a else z :: a)) + (node k s t).eval a := by
  simp only [eval, List.length_cons, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, zero_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    cases h : s j <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    simp [Fin.val_succ,Nat.succ_add]

theorem eval_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (t : Tree) (a : List R) : t.eval (a.map φ) = φ (t.eval a) := by
  induction t generalizing a with
  | node k s t ih =>
    induction a with
    | nil => simp
    | cons z a ha =>
      simp only [List.map_cons,eval_cons,ha,map_add,map_mul,map_prod]
      congr 2
      apply Finset.prod_congr rfl
      intro j _
      cases hj : s j with
      | true => simpa [hj] using ih j a
      | false => simpa [hj] using ih j (z :: a)

theorem eval_drop_zero {R : Type*} [CommSemiring R] (t : Tree) (a : List R) :
    t.eval (0 :: a) = t.eval a := by
  cases t
  rw [eval_cons,zero_mul,zero_add]

theorem eval_append_zero {R : Type*} [CommSemiring R] (t : Tree) (a : List R) :
    t.eval (a ++ [0]) = t.eval a := by
  induction t generalizing a with
  | node k s t ih =>
    induction a with
    | nil => simp [eval_drop_zero]
    | cons x a h =>
      simp only [List.cons_append,eval_cons,h]
      congr 1
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      cases hj : s j with
      | true => simpa [hj] using ih j a
      | false => simpa [hj] using ih j (x :: a)

theorem eval_scale {R : Type*} [CommSemiring R] (t : Tree) (c : R) (a : List R) :
    t.eval (a.map (c * ·)) = c^t.size * t.eval a := by
  induction t generalizing a with
  | node k s t ih =>
    induction a with
    | nil => simp
    | cons z a ha =>
      simp only [List.map_cons,eval_cons,ha,mul_add]
      congr 1
      have hc (j : Fin k) : (t j).eval (if s j then a.map (c * ·) else c * z :: a.map (c * ·)) =
          c ^ (t j).size * (t j).eval (if s j then a else z :: a) := by
        cases hj : s j with
        | true => simpa [hj] using ih j a
        | false => simpa [hj] using ih j (z :: a)
      simp only [hc,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,size,pow_succ]
      ac_rfl

/-- Two decorated rooted trees are isomorphic if their children can be bijected
with both the edge flags and the recursive rooted isomorphisms preserved. -/
inductive Iso : Tree → Tree → Prop where
  | node {k l s t u v} (e : Fin k ≃ Fin l) (flag : ∀ i, s i = t (e i))
      (below : ∀ i, Iso (u i) (v (e i))) : Iso (node k s u) (node l t v)

theorem Iso.eval_eq {x y : Tree} (h : Iso x y) {R : Type*} [CommSemiring R] (a : List R) :
    x.eval a = y.eval a := by
  induction h generalizing a with
  | node e flags _ ih =>
    simp only [eval]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Fintype.prod_equiv e
    intro j
    rw [flags,ih]

end Tree

end RootedEnumerator
