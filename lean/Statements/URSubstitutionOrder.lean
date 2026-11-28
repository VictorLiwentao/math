module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

section

namespace URSubstitution

/-- Colors of the vertices remaining after deletion: a weakly increasing chain
a ≤ b ≤ c in Fin m and an independent color t. The smaller finite palettes
for b and a encode their inequalities literally. -/
abbrev Core (m : ℕ) := Σ c : Fin m, Σ b : Fin (c.val+1), Fin (b.val+1) × Fin m

/-- Put k incomparable vertices at the marked site. Their only upper bound is
b in the first poset and t in the second, retaining all outside comparisons. -/
abbrev Assignments (right : Bool) (m k : ℕ) :=
  Σ z : Core m, Fin k → Fin ((if right then z.2.2.2.val else z.2.1.val)+1)

def count (right : Bool) (m k : ℕ) : ℕ := Fintype.card (Assignments right m k)

def paletteSum (f : ℕ → ℕ) (m : ℕ) := ∑ i : Fin m, f i.val

theorem prefix_succ (f : ℕ → ℕ) (m : ℕ) : paletteSum f (m+1) = paletteSum f m + f m := by
  unfold paletteSum
  rw [Fin.sum_univ_castSucc]
  rfl

theorem linear_sum (m : ℕ) : 2 * paletteSum (fun i => i+1) m = m*(m+1) := by
  induction m with
  | zero => simp [paletteSum]
  | succ n ih => rw [prefix_succ,Nat.mul_add,ih]; ring

theorem square_sum (m : ℕ) : 6 * paletteSum (fun i => (i+1)^2) m = m*(m+1)*(2*m+1) := by
  induction m with
  | zero => simp [paletteSum]
  | succ n ih => rw [prefix_succ,Nat.mul_add,ih]; ring

def chainCount (m : ℕ) := paletteSum (fun c => paletteSum (fun b => b+1) (c+1)) m
def forkCount (m : ℕ) := paletteSum (fun c => paletteSum (fun b => (b+1)^2) (c+1)) m


theorem chains (m : ℕ) : 6 * chainCount m = m*(m+1)*(m+2) := by
  induction m with
  | zero => simp [chainCount,paletteSum]
  | succ n ih =>
    change 6*(paletteSum _ (n+1)) = _
    rw [prefix_succ,Nat.mul_add]
    change 6*chainCount n + 6*paletteSum _ (n+1) = _
    rw [ih,show (6:ℕ) = 3*2 from rfl,Nat.mul_assoc 3 2,linear_sum]
    ring


theorem forks (m : ℕ) : 12 * forkCount m = m*(m+1)^2*(m+2) := by
  induction m with
  | zero => simp [forkCount,paletteSum]
  | succ n ih =>
    change 12*(paletteSum _ (n+1)) = _
    rw [prefix_succ,Nat.mul_add]
    change 12*forkCount n + 12*paletteSum _ (n+1) = _
    rw [ih,show (12:ℕ) = 2*6 from rfl,Nat.mul_assoc 2 6,square_sum]
    ring

theorem cardinal_formula (side : Bool) (m k : ℕ) : count side m k =
    ∑ c : Fin m, ∑ b : Fin (c.val+1), ∑ _a : Fin (b.val+1),
      ∑ t : Fin m, ((if side then t.val else b.val)+1)^k := by
  simp [count,Assignments,Core,Fintype.card_sigma,Fintype.card_pi,Fintype.sum_sigma,
    Fintype.sum_prod_type]

theorem original_left (m : ℕ) : count false m 1 = m * forkCount m := by
  rw [cardinal_formula]
  simp only [Bool.false_eq_true,ite_false,pow_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold forkCount paletteSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  change (b.val+1)*(m*(b.val+1)) = m*(b.val+1)^2
  ring

theorem original_right (m : ℕ) : count true m 1 = chainCount m * paletteSum (fun t => t+1) m := by
  rw [cardinal_formula]
  simp only [ite_true,pow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold chainCount paletteSum
  simp_rw [Finset.sum_mul]
  rfl

/-- The two marked five-element posets have equal order polynomials on all
palettes, identical deletion cores, and distinct polynomials after substituting
the same two-element antichain. -/
theorem counterexample :
    (∀ m, count false m 1 = count true m 1) ∧
    (∀ m, count false m 0 = count true m 0) ∧ count false 3 2 = 138 ∧ count true 3 2 = 140 := by
  constructor
  · intro m
    rw [original_left,original_right]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12)
    calc 12 * (m * forkCount m) = m * (12 * forkCount m) := by ring
         _ = m * (m*(m+1)^2*(m+2)) := by rw [forks]
         _ = (m*(m+1)*(m+2)) * (m*(m+1)) := by ring
         _ = (6*chainCount m)*(2*paletteSum (fun t => t+1) m) := by rw [chains,linear_sum]
         _ = _ := by ring
  · refine ⟨fun m => ?_,?_,?_⟩
    · simp only [cardinal_formula,pow_zero]
    · rw [cardinal_formula]
      decide
    · rw [cardinal_formula]
      decide

end URSubstitution

end

section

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

end
