module

public import SolvedProblems.URSubstitution
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace URSubstitution

inductive Vertex (k : ℕ) where
  | a | b | c | t | point (i : Fin k)
  deriving DecidableEq

/-- The transitive order relation after substituting k independent points.
The vertices a,b,c form a chain; vertex t is the other original component. -/
def cmp {k : ℕ} (right : Bool) (x y : Vertex k) : Prop :=
  x = y ∨ x = .a ∧ (y = .b ∨ y = .c) ∨ x = .b ∧ y = .c ∨
    (∃ i, x = .point i) ∧ (if right then y = .t else y = .b ∨ y = .c)

theorem cmp_partial {k : ℕ} (r : Bool) : IsPartialOrder (Vertex k) (cmp r) where
  refl x := Or.inl rfl
  trans := by
    intro x y z
    cases r <;> cases x <;> cases y <;> cases z <;> simp_all [cmp]
  antisymm := by
    intro x y
    cases r <;> cases x <;> cases y <;> simp_all [cmp]

def WeakMaps (r : Bool) (m k : ℕ) :=
  {f : Vertex k → Fin m // ∀ x y, cmp r x y → f x ≤ f y}

def decode {r : Bool} {m k : ℕ} (z : Assignments r m k) : Vertex k → Fin m
  | .c => z.1.1
  | .b => ⟨z.1.2.1.val,(Nat.le_of_lt_succ z.1.2.1.isLt).trans_lt z.1.1.isLt⟩
  | .a => ⟨z.1.2.2.1.val,(Nat.le_of_lt_succ z.1.2.2.1.isLt).trans_lt
      ((Nat.le_of_lt_succ z.1.2.1.isLt).trans_lt z.1.1.isLt)⟩
  | .t => z.1.2.2.2
  | .point i => ⟨(z.2 i).val,by
      have h := (z.2 i).isLt
      have hb := z.1.2.1.isLt
      have hc := z.1.1.isLt
      have ht := z.1.2.2.2.isLt
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> omega⟩

theorem decode_weak {r : Bool} {m k : ℕ} (z : Assignments r m k) :
    ∀ x y, cmp r x y → decode z x ≤ decode z y := by
  intro x y h
  rcases h with rfl | ⟨rfl,h|h⟩ | ⟨rfl,rfl⟩ | ⟨⟨i,rfl⟩,hy⟩
  · rfl
  · subst y; exact Nat.le_of_lt_succ z.1.2.2.1.isLt
  · subst y; exact (Nat.le_of_lt_succ z.1.2.2.1.isLt).trans (Nat.le_of_lt_succ z.1.2.1.isLt)
  · exact Nat.le_of_lt_succ z.1.2.1.isLt
  · cases r
    · change y = .b ∨ y = .c at hy
      rcases hy with rfl | rfl
      · exact Nat.le_of_lt_succ (z.2 i).isLt
      · exact (Nat.le_of_lt_succ (z.2 i).isLt).trans (Nat.le_of_lt_succ z.1.2.1.isLt)
    · change y = .t at hy
      subst y
      exact Nat.le_of_lt_succ (z.2 i).isLt

def encode {r : Bool} {m k : ℕ} (z : WeakMaps r m k) : Assignments r m k :=
  ⟨⟨z.val .c,⟨⟨(z.val .b).val,Nat.lt_succ_of_le (z.property .b .c (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))⟩,
    ⟨(z.val .a).val,Nat.lt_succ_of_le (z.property .a .b (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩)))⟩,z.val .t⟩⟩,
    fun i => ⟨(z.val (.point i)).val,by
      cases r
      · exact Nat.lt_succ_of_le (z.property _ .b (Or.inr (Or.inr (Or.inr ⟨⟨i,rfl⟩,Or.inl rfl⟩))))
      · exact Nat.lt_succ_of_le (z.property _ .t (Or.inr (Or.inr (Or.inr ⟨⟨i,rfl⟩,rfl⟩))))⟩⟩

def coloringEquiv (r : Bool) (m k : ℕ) : Assignments r m k ≃ WeakMaps r m k where
  toFun z := ⟨decode z,decode_weak z⟩
  invFun := encode
  left_inv z := rfl
  right_inv z := Subtype.ext (funext fun x => by cases x <;> rfl)

theorem order_counterexample :
    (∀ m, Nat.card (WeakMaps false m 1) = Nat.card (WeakMaps true m 1)) ∧
    (∀ m, Nat.card (WeakMaps false m 0) = Nat.card (WeakMaps true m 0)) ∧
    Nat.card (WeakMaps false 3 2) = 138 ∧ Nat.card (WeakMaps true 3 2) = 140 := by
  have counted (r m k) : Nat.card (WeakMaps r m k) = count r m k :=
    (Nat.card_congr (coloringEquiv r m k).symm).trans Nat.card_eq_fintype_card
  simp only [counted]
  exact counterexample

end URSubstitution
