module

public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace BoundedChoice
open Set

open scoped Classical

universe u
abbrev Prefix (B : ℕ → Type u) (i : ℕ) := (t : Fin (i+1)) → B t.val

def live {B : ℕ → Type u} (W : (i : ℕ) → Finset (Prefix B i)) : Set ℕ :=
  {i | (W i).Nonempty}

def uniqueAt {B : ℕ → Type u} (W : (i : ℕ) → Finset (Prefix B i)) (j i : ℕ) :=
  ∃ h : j ≤ i, (W i).Nonempty ∧ ∃ a : B j, ∀ p ∈ W i, p ⟨j,by omega⟩ = a

/-- At the first level with a unique coordinate value, that value is
determined by the candidates. No order on the coordinate alphabet is used. -/
theorem unique_coordinate {B : ℕ → Type u} {W : (i : ℕ) → Finset (Prefix B i)} (j : ℕ)
    (h : ∃ i, uniqueAt W j i) :
    ∃! a : B j, ∃ ij : j ≤ Nat.find h, ∀ p ∈ W (Nat.find h), p ⟨j,by omega⟩ = a := by
  obtain ⟨ij,hne,a,ha⟩ := Nat.find_spec h
  refine ⟨a,⟨ij,ha⟩,?_⟩
  rintro b ⟨_,hb⟩
  obtain ⟨p,hp⟩ := hne
  exact (hb _ hp).symm.trans (ha _ hp)

/-- Boundedly many finite approximations on unbounded levels suffice for
a global choice. Each induction step makes at most one finite choice. -/
theorem bounded_candidates {B : ℕ → Type u} [∀ j, Finite (B j)] (n : ℕ)
    (W : (i : ℕ) → Finset (Prefix B i)) (inf : (live W).Infinite)
    (bound : ∀ i, (W i).card ≤ n) : Nonempty ((j : ℕ) → B j) := by
  classical
  induction n generalizing W with
  | zero =>
    obtain ⟨i,hi⟩ := inf.nonempty
    have := Finset.card_pos.mpr hi
    have := bound i
    omega
  | succ n ih =>
    by_cases all : ∀ j, ∃ i, uniqueAt W j i
    · exact ⟨fun j => (unique_coordinate j (all j)).exists.choose⟩
    push_neg at all
    obtain ⟨j,bad⟩ := all
    let prune (a : B j) (i : ℕ) : Finset (Prefix B i) :=
      if ij : j ≤ i then (W i).filter (fun p => p ⟨j,by omega⟩ = a) else ∅
    have cover : live W ⊆ Iio j ∪ ⋃ a : B j, live (prune a) := by
      intro i hi
      by_cases ij : j ≤ i
      · right
        obtain ⟨p,hp⟩ := hi
        exact mem_iUnion.mpr ⟨p ⟨j,by omega⟩,p,by simp [prune,ij,hp]⟩
      · exact Or.inl (Nat.lt_of_not_ge ij)
    obtain ⟨a,ha⟩ : ∃ a : B j, (live (prune a)).Infinite := by
      by_contra! h
      exact inf (((finite_Iio j).union (finite_iUnion h)).subset cover)
    apply ih (prune a) ha
    intro i
    by_cases ij : j ≤ i
    · simp only [prune,dif_pos ij]
      by_cases ne : (W i).Nonempty
      · have proper : (W i).filter (fun p => p ⟨j,by omega⟩ = a) ⊂ W i := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.filter_subset _ _,?_⟩
          intro eq
          apply bad i
          exact ⟨ij,ne,a,fun p hp => (Finset.mem_filter.mp (show p ∈ (W i).filter (fun p => p ⟨j,by omega⟩ = a) from eq.symm ▸ hp)).2⟩
        have := Finset.card_lt_card proper
        have := bound i
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
    · simp [prune,ij]

end BoundedChoice
