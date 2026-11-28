module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace OwnLimit
open Set

abbrev Point := Set ℕ

/-- The basic Cantor cylinder specified by agreement below k. -/
def Near (a b : Point) (k : ℕ) := ∀ j < k, j ∈ a ↔ j ∈ b

theorem near_refl (a : Point) (k : ℕ) : Near a a k := fun _ _ => Iff.rfl

theorem near_mono {a b : Point} {k l : ℕ} (h : Near a b l) (kl : k ≤ l) : Near a b k :=
  fun i hi => h i (hi.trans_le kl)

theorem near_trans {a b c : Point} {k : ℕ} (ab : Near a b k) (bc : Near b c k) :
    Near a c k := fun i hi => (ab i hi).trans (bc i hi)

theorem different_prefix {a b : Point} (ne : a ≠ b) : ∃ k, ¬Near a b k := by
  by_contra! h
  exact ne (Set.ext (fun j => h (j+1) j (Nat.lt_succ_self _)))

def indices (s : ℕ → Point) (a : Point) (x : Point) (k : ℕ) : Set ℕ :=
  {i | i ∈ a ∧ Near (s i) x k}

def cluster (s : ℕ → Point) (a : Point) : Set Point :=
  {x | ∀ k, (indices s a x k).Infinite}

def Converges (s : ℕ → Point) (B x : Point) : Prop :=
  B.Infinite ∧ ∀ k, {i ∈ B | ¬Near (s i) x k}.Finite

theorem cluster_mono (s : ℕ → Point) {a b : Point} (ab : a ⊆ b) :
    cluster s a ⊆ cluster s b := fun _ hx k => (hx k).mono (fun _ h => ⟨ab h.1,h.2⟩)

theorem cluster_union (s : ℕ → Point) (a b : Point) :
    cluster s (a ∪ b) = cluster s a ∪ cluster s b := by
  classical
  apply le_antisymm _ (Set.union_subset (cluster_mono _ subset_union_left) (cluster_mono _ subset_union_right))
  intro x hx
  by_contra ne
  have ha : ¬ ∀ k, (indices s a x k).Infinite := fun h => ne (Or.inl h)
  have hb : ¬ ∀ k, (indices s b x k).Infinite := fun h => ne (Or.inr h)
  push Not at ha hb
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  apply hx (max i j)
  apply (hi.union hj).subset
  intro t ht
  rcases ht.1 with h | h
  · exact Or.inl ⟨h,near_mono ht.2 (le_max_left ..)⟩
  · exact Or.inr ⟨h,near_mono ht.2 (le_max_right ..)⟩

theorem cluster_finite_indices (s : ℕ → Point) {a : Point} (h : a.Finite) : cluster s a = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hx 0 (h.subset fun _ hi => hi.1)

theorem common_cluster (s : ℕ → Point) {a B y : Point} (inf : (a ∩ B).Infinite)
    (h : Converges s B y) : y ∈ cluster s a := by
  intro k
  exact (inf.sdiff (h.2 k)).mono fun i hi =>
    ⟨hi.1.1,by_contra fun ne => hi.2 ⟨hi.1.2,ne⟩⟩

theorem other_limit {s : ℕ → Point} {B y z : Point} (h : Converges s B y)
    (ne : z ≠ y) : z ∉ cluster s B := by
  obtain ⟨k,hk⟩ := different_prefix ne
  intro hz
  apply hz k
  apply (h.2 k).subset
  rintro i ⟨hi,near⟩
  exact ⟨hi,fun hiy => hk (near_trans (fun j hj => (near j hj).symm) hiy)⟩

theorem cluster_of_converges {s : ℕ → Point} {B y : Point} (h : Converges s B y) :
    cluster s B = {y} := by
  ext z
  constructor
  · intro hz
    by_contra ne
    exact other_limit h ne hz
  · rintro rfl
    exact common_cluster s (by simpa using h.1) h

end OwnLimit
