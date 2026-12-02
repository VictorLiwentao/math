module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
namespace StrongSettling

/-- At level L only rows 0 through L occur. Values of the Boolean relation
outside that finite set are irrelevant to the allocation. -/
structure LocalOrders where
  lt : ℕ → ℕ → ℕ → Bool
  trans : ∀ l {p q r}, lt l p q → lt l q r → lt l p r
  irrefl : ∀ l p, lt l p p = false

namespace LocalOrders

abbrev Block := ℕ × ℕ

def lower (O : LocalOrders) (l p : ℕ) := (range (l+1)).filter (fun q => O.lt l q p)

def rank (O : LocalOrders) (l p : ℕ) := (O.lower l p).card

theorem rank_le (O : LocalOrders) (l p : ℕ) : O.rank l p ≤ l+1 := by
  simpa only [rank,lower,card_range] using card_le_card (filter_subset (fun q => O.lt l q p) (range (l+1)))

theorem rank_lt (O : LocalOrders) {l p q : ℕ} (row : p≤l) (h : O.lt l p q) : O.rank l p < O.rank l q := by
  have sub : O.lower l p ⊆ O.lower l q := by
    intro x hx
    obtain ⟨hx,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,O.trans l lt h⟩
  apply card_lt_card
  apply ssubset_of_subset_of_ne sub
  intro same
  have mem : p ∈ O.lower l q := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  rw [← same] at mem
  have loop := (mem_filter.mp mem).2
  simp [O.irrefl] at loop

/-- Blocks whose signals may move the indicated block (level, row). -/
def sources (O : LocalOrders) (b : Block) : Finset Block :=
  ((range (b.1+1)) ×ˢ (range (b.1+1))).filter fun a =>
    0<a.1 ∧ b.2≤a.1 ∧ a.2≤a.1 ∧ O.lt a.1 b.2 a.2

/-- Blocks that may still contribute a later low entry after a final signal.
The signal acts at level k+1, and only blocks at levels at most k remain. -/
def earlier (O : LocalOrders) (b : Block) : Finset Block :=
  ((range (b.1+1)) ×ˢ (range (b.1+1))).filter fun a =>
    a.2≤a.1 ∧ O.lt (b.1+1) a.2 b.2

def priority (l i : ℕ) := (l+2)^2+i

private theorem priority_level {a b i j : ℕ} (h : a<b) (bound : i≤a+2) :
    priority a i < priority b j := by
  have next : (a+3)^2 ≤ (b+2)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold priority
  nlinarith

def versionIndex (O : LocalOrders) (b : Block) :=
  priority b.1 (b.1+1-O.rank b.1 b.2)

theorem version_before (O : LocalOrders) {a b : Block} (h : a ∈ O.sources b) :
    O.versionIndex a < O.versionIndex b := by
  obtain ⟨ha,_,hp,_,edge⟩ := mem_filter.mp h
  have le : a.1≤b.1 := by exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha).1)
  rcases le.lt_or_eq with small|eq
  · exact priority_level small (by omega)
  · have strict := O.rank_lt hp edge
    have bound := O.rank_le a.1 a.2
    unfold versionIndex priority
    rw [← eq]
    omega

def capacityIndex (O : LocalOrders) (b : Block) :=
  priority b.1 (O.rank (b.1+1) b.2)

theorem capacity_before (O : LocalOrders) {a b : Block} (h : a ∈ O.earlier b) :
    O.capacityIndex a < O.capacityIndex b := by
  obtain ⟨ha,ar,edge⟩ := mem_filter.mp h
  have le : a.1≤b.1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha).1)
  rcases le.lt_or_eq with small|eq
  · exact priority_level small (O.rank_le ..)
  · have strict := O.rank_lt (show a.2≤b.1+1 by omega) edge
    unfold capacityIndex priority
    rw [eq]
    omega

/-- The initial version plus one possible move for every distinct signal at
every version of a source block. The recursion visits earlier levels first
and the reverse local order within a level. -/
def versions (O : LocalOrders) (b : Block) : ℕ :=
  1 + ∑ a ∈ (O.sources b).attach, (a.val.1+1)*O.versions a.val
termination_by O.versionIndex b
decreasing_by exact O.version_before a.property

/-- A finite pool of physical response slots. Within a level its recursion
uses the forward order at the next level. -/
def capacity (O : LocalOrders) (b : Block) : ℕ :=
  (b.1+2)^2 * O.versions (b.1+1,b.2) *
    (1 + ∑ a ∈ (O.earlier b).attach, (O.capacity a.val+O.versions a.val+1))
termination_by O.capacityIndex b
decreasing_by exact O.capacity_before a.property

/-- The formula protects every finite execution whose event counts obey the
local allocation rules. In particular, the distinct requested responses can
never exceed the initially reserved capacity. -/
theorem allocation (O : LocalOrders) (v sig req ent : Block → ℕ)
    (moves : ∀ b, v b ≤ 1 + ∑ a ∈ (O.sources b).attach, sig a.val)
    (once : ∀ a, sig a ≤ (a.1+1)*v a)
    (entries : ∀ a, ent a ≤ req a + v a + 1)
    (requests : ∀ b, req b ≤ (b.1+2) * sig (b.1+1,b.2) *
      (1+ ∑ a ∈ (O.earlier b).attach, ent a.val)) :
    (∀ b, v b ≤ O.versions b) ∧ ∀ b, req b ≤ O.capacity b := by
  have ver (b : Block) : v b ≤ O.versions b := by
    induction b using (measure O.versionIndex).wf.induction with
    | h b ih =>
      rw [versions]
      apply (moves b).trans
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro a _
      exact (once _).trans (Nat.mul_le_mul_left _ (ih _ (O.version_before a.property)))
  refine ⟨ver,fun b => ?_⟩
  induction b using (measure O.capacityIndex).wf.induction with
  | h b ih =>
    rw [capacity]
    apply (requests b).trans
    apply Nat.mul_le_mul
    · have bound := (once (b.1+1,b.2)).trans (Nat.mul_le_mul_left _ (ver _))
      simpa only [sq,Nat.mul_assoc] using Nat.mul_le_mul_left (b.1+2) bound
    · apply Nat.add_le_add_left
      apply sum_le_sum
      intro a _
      exact (entries a.val).trans (by have hc := ih _ (O.capacity_before a.property); have hv := ver a.val; omega)

end LocalOrders
end StrongSettling
