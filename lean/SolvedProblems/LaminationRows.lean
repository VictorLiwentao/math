module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lamination
/-- A finite polynomial is stored by its integer-indexed coefficient sequence,
extended by zero in negative degree. The recursions below begin at constants. -/
abbrev Poly := ℤ → ℕ
def const (n : ℕ) : Poly := fun i => if i=0 then n else 0
def add (u v : Poly) : Poly := fun i => u i+v i
def timesX (u : Poly) : Poly := fun i => u (i-1)
def LC (u : Poly) : Prop := ∀ j, u (j-1)*u (j+1) ≤ u j * u j
abbrev Tag := ℤ × Bool
def idx (r : Tag) : ℤ := 2*r.1 + (if r.2 then 1 else 0)
def row (u v : Poly) (r : Tag) (j : ℤ) :=
  (if r.2 then v else u) (j-r.1)
def succ (r : Tag) : Tag := if r.2 then (r.1+1,false) else (r.1,true)
def prev (r : Tag) : Tag := if r.2 then (r.1,false) else (r.1-1,true)
theorem idx_succ (r : Tag) : idx (succ r) = idx r + 1 := by rcases r with ⟨m,b⟩; cases b <;> simp [idx,succ] <;> omega
theorem idx_prev (r : Tag) : idx (prev r) = idx r - 1 := by rcases r with ⟨m,b⟩; cases b <;> simp [idx,prev] <;> omega
theorem idx_inj {r s : Tag} (h : idx r = idx s) : r=s := by
  rcases r with ⟨m,b⟩; rcases s with ⟨n,c⟩; cases b <;> cases c <;> simp_all [idx] <;> omega

def TP (u v : Poly) : Prop := ∀ r s, idx r ≤ idx s → ∀ i j : ℤ, i≤j →
  row u v r j * row u v s i ≤ row u v r i * row u v s j

theorem tp_const (a b : ℕ) : TP (const a) (const b) := by
  intro ⟨m,c⟩ ⟨n,d⟩ h i j hij
  have mn : m≤n := by cases c <;> cases d <;> simp [idx] at h <;> omega
  by_cases e : i=j
  · subst j; exact le_rfl
  by_cases e' : j=m ∧ i=n
  · omega
  rcases not_and_or.mp e' with hm|hn
  · cases c <;> simp [row,const,sub_ne_zero.mpr hm]
  · cases d <;> simp [row,const,sub_ne_zero.mpr hn]

/-- Replacing selected rows by their sum with the following row preserves
all ordered two-by-two minor inequalities. -/
theorem next_step {u v p q : Poly} (h : TP u v) (a : Tag → ℕ)
    (rule : ∀ r j, row p q r j = row u v r j + a r * row u v (succ r) j) : TP p q := by
  intro r s rs i j ij
  rcases eq_or_lt_of_le rs with eq | lt
  · obtain rfl := idx_inj eq; exact le_of_eq (Nat.mul_comm ..)
  have h00 := h r s rs i j ij
  have h01 := h r (succ s) (by rw [idx_succ]; omega) i j ij
  have h10 := h (succ r) s (by rw [idx_succ]; omega) i j ij
  have h11 := h (succ r) (succ s) (by rw [idx_succ,idx_succ]; omega) i j ij
  simp only [rule]
  nlinarith [Nat.mul_le_mul_left (a s) h01,Nat.mul_le_mul_left (a r) h10,Nat.mul_le_mul_left (a r*a s) h11]

theorem prev_step {u v p q : Poly} (h : TP u v) (a : Tag → ℕ)
    (rule : ∀ r j, row p q r j = row u v r j + a r * row u v (prev r) j) : TP p q := by
  intro r s rs i j ij
  rcases eq_or_lt_of_le rs with eq | lt
  · obtain rfl := idx_inj eq; exact le_of_eq (Nat.mul_comm ..)
  have h00 := h r s rs i j ij
  have h01 := h r (prev s) (by rw [idx_prev]; omega) i j ij
  have h10 := h (prev r) s (by rw [idx_prev]; omega) i j ij
  have h11 := h (prev r) (prev s) (by rw [idx_prev,idx_prev]; omega) i j ij
  simp only [rule]
  nlinarith [Nat.mul_le_mul_left (a s) h01,Nat.mul_le_mul_left (a r) h10,Nat.mul_le_mul_left (a r*a s) h11]

theorem add_left {u v} (h : TP u v) : TP (add u v) v := by
  apply next_step h (fun r => if r.2 then 0 else 1)
  rintro ⟨m,b⟩ j; cases b <;> simp [row,add,succ]

theorem add_right {u v} (h : TP u v) : TP u (add u v) := by
  apply prev_step h (fun r => if r.2 then 1 else 0)
  rintro ⟨m,b⟩ j; cases b <;> simp [row,add,prev,Nat.add_comm]

theorem mixed_right {u v} (h : TP u v) : TP u (add (timesX u) v) := by
  apply next_step h (fun r => if r.2 then 1 else 0)
  rintro ⟨m,b⟩ j
  have eq : j-m-1 = j-(m+1) := by omega
  cases b <;> simp [row,add,timesX,succ,Nat.add_comm,eq]

theorem turn {u v} (h : TP u v) : TP v (timesX u) := by
  have rule (r : Tag) (j : ℤ) : row v (timesX u) r j = row u v (succ r) j := by
    rcases r with ⟨m,b⟩; cases b <;> simp [row,succ,timesX] <;> congr 1 <;> omega
  intro r s rs i j ij
  simp only [rule]
  exact h _ _ (by rw [idx_succ,idx_succ]; omega) _ _ ij

theorem lc_left {u v} (h : TP u v) : LC u := by
  intro j
  have hh := h (0,false) (1,false) (by decide) j (j+1) (by omega)
  simpa [row,Nat.mul_comm] using hh

theorem lc_right {u v} (h : TP u v) : LC v := lc_left (turn h)

end Lamination
