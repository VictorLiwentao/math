module

public import SolvedProblems.OwnLimitCantor
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace OwnLimit
open Set

def DenseSequence (s : ℕ → Point) : Prop := ∀ y k, ∃ i, Near (s i) y k

theorem cylinder_infinite (y : Point) (k : ℕ) : {z : Point | Near z y k}.Infinite := by
  let f (n : ℕ) : Point := insert (k+n) (y ∩ Iio k)
  apply (Set.infinite_range_of_injective (f := f) ?_).mono
  · rintro _ ⟨n,rfl⟩ j hj
    change j ∈ insert (k+n) (y ∩ Iio k) ↔ _
    simp [show j ≠ k+n by omega,hj]
  · intro n m eq
    have mem : k+n ∈ f m := eq ▸ Set.mem_insert _ _
    rcases mem with e | h
    · omega
    · have : k+n < k := h.2
      omega

theorem abundant {s : ℕ → Point} (dense : DenseSequence s) (y : Point) (k : ℕ) :
    {i | Near (s i) y k}.Infinite := by
  classical
  intro fin
  let F := fin.toFinset
  obtain ⟨z,zy,out⟩ := (cylinder_infinite y k).exists_notMem_finite (fin.image s)
  have diff (i : F) : ¬ s i.val = z := fun e => out ⟨i,fin.mem_toFinset.mp i.property,e⟩
  choose width hw using fun i : F => different_prefix (diff i)
  let b := max k (Finset.univ.sup width)
  obtain ⟨t,ht⟩ := dense z b
  have good : Near (s t) y k := near_trans (near_mono ht (le_max_left ..)) zy
  let i : F := ⟨t,fin.mem_toFinset.mpr good⟩
  exact hw i (near_mono ht ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right ..)))

theorem avoid_one {s : ℕ → Point} (dense : DenseSequence s) {a : Point}
    (small : (cluster s a).Finite) (y : Point) (k : ℕ) :
    ∃ i ≥ k, Near (s i) y k ∧ i ∉ a := by
  classical
  obtain ⟨z,hz,hout⟩ := (cylinder_infinite y k).exists_notMem_finite small
  change ¬∀ l, (indices s a z l).Infinite at hout
  push Not at hout
  obtain ⟨l,finite⟩ := hout
  have inf := abundant dense z (max k l)
  obtain ⟨i,hi,avoid⟩ := inf.exists_notMem_finite (finite.union (Set.finite_Iio k))
  refine ⟨i,le_of_not_gt (fun h => avoid (Or.inr h)),near_trans (near_mono hi (le_max_left ..)) hz,?_⟩
  exact fun h => avoid (.inl ⟨h,near_mono hi (le_max_right ..)⟩)

/-- A convergent private subsequence can avoid every member of any countable
family of index sets whose ordinary cluster sets are finite. -/
theorem avoid_family {s : ℕ → Point} (dense : DenseSequence s) (D : Set Point) (ct : D.Countable)
    (small : ∀ a ∈ D, (cluster s a).Finite) (y : Point) :
    ∃ W : Point, Converges s W y ∧ ∀ a ∈ D, (W ∩ a).Finite := by
  classical
  have enum : ∃ f : ℕ → Point, D ⊆ range f ∧ ∀ i, (cluster s (f i)).Finite := by
    rcases D.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => ∅,empty_subset _,fun _ => by rw [cluster_finite_indices _ finite_empty]; exact finite_empty⟩
    · obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
      exact ⟨f,Subset.rfl,fun i => small _ (mem_range_self i)⟩
  obtain ⟨f,cover,ok⟩ := enum
  let b : ℕ → Point := Nat.rec ∅ (fun n t => f n ∪ t)
  have good (n) : (cluster s (b n)).Finite := by
    induction n with
    | zero => rw [show b 0 = ∅ from rfl,cluster_finite_indices _ finite_empty]; exact finite_empty
    | succ n ih => rw [show b (n+1) = _ from rfl,cluster_union]; exact (ok n).union ih
  have incl {i n} (lt : i < n) : f i ⊆ b n := by
    induction n with
    | zero => omega
    | succ n ih =>
      change _ ⊆ f n ∪ b n
      rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl | h
      · exact subset_union_left
      · exact (ih h).trans subset_union_right
  choose idx late near avoids using fun n => avoid_one dense (good n) y n
  refine ⟨range idx,⟨?_,?_⟩,?_⟩
  · exact Set.infinite_of_forall_exists_gt fun n => ⟨idx (n+1),mem_range_self _,by have := late (n+1); omega⟩
  · intro k
    apply ((Set.finite_Iio k).image idx).subset
    rintro _ ⟨⟨i,rfl⟩,bad⟩
    exact ⟨i,lt_of_not_ge (fun h => bad (near_mono (near i) h)),rfl⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := cover ha
    apply ((Set.finite_Iic j).image idx).subset
    rintro _ ⟨⟨i,rfl⟩,mem⟩
    exact ⟨i,le_of_not_gt (fun h => avoids i (incl h mem)),rfl⟩

end OwnLimit
