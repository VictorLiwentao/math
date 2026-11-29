module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace VanishingNoise

open scoped Classical

/-- A deterministic generator acts on the entire ordered sample history. -/
structure Generator where
  predict : List ℕ → ℕ
  fresh : ∀ l, predict l ∉ l

def history (s : ℕ → ℕ) (t : ℕ) : List ℕ := (List.range t).map s

noncomputable def errors (s : ℕ → ℕ) (L : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun t => s t ∉ L

/-- The corruption frequency tends to zero, in integer reciprocal tests. -/
def Qualifies (s : ℕ → ℕ) (L : Set ℕ) : Prop :=
  Function.Injective s ∧ L ⊆ Set.range s ∧
    ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (errors s L n).card ≤ n

noncomputable def mistakes (g : Generator) (s : ℕ → ℕ) (L : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun t => g.predict (history s t) ∉ L

def core {ι : Type*} (L : ι → Set ℕ) (I : Finset ι) : Set ℕ := {x | ∀ i ∈ I, x ∈ L i}

theorem arbitrary_stream_upper {ι : Type*} [Countable ι] (L : ι → Set ℕ)
    (h : ∀ I, (core L I).Infinite) :
    ∃ (g : Generator) (cap : ι → ℕ), ∀ i s n, (mistakes g s (L i) n).card ≤ cap i := by
  classical
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat ι
  let early (t : ℕ) := (Set.Finite.preimage inj.injOn (Set.finite_le_nat t)).toFinset
  have early_mem (t : ℕ) (i : ι) : i ∈ early t ↔ code i ≤ t := by simp [early]
  have avail (l : List ℕ) := (h (early l.length)).exists_notMem_finset l.toFinset
  let g : Generator := ⟨fun l => (avail l).choose, fun l hmem =>
    (avail l).choose_spec.2 (List.mem_toFinset.mpr hmem)⟩
  refine ⟨g, code, fun i s n => ?_⟩
  have sub : mistakes g s (L i) n ⊆ Finset.range (code i) := by
    intro t ht
    rw [Finset.mem_range]
    by_contra! late
    have hm := (Finset.mem_filter.mp ht).2
    apply hm
    apply (avail (history s t)).choose_spec.1 i
    exact (early_mem _ _).2 (by simpa [history] using late)
  simpa using Finset.card_le_card sub

/-- Continue the initial segment 0,...,B-1 by precisely the target elements above it. -/
theorem exhaustive_extension (L : Set ℕ) (inf : L.Infinite) (B : ℕ) :
    ∃ s, Qualifies s L ∧ (∀ t < B, s t = t) ∧ (∀ t ≥ B, s t ∈ L) := by
  classical
  let p (x : ℕ) := x ∈ L ∧ B ≤ x
  have hi : (Set.ofPred p).Infinite := by
    intro hf
    apply inf
    apply ((Set.finite_lt_nat B).union hf).subset
    intro x hx
    by_cases h : x < B
    · exact Or.inl h
    · exact Or.inr ⟨hx,Nat.le_of_not_gt h⟩
  let s (t : ℕ) := if t < B then t else Nat.nth p (t-B)
  have left (t) (ht : t < B) : s t = t := ite_eq_left ht
  have right (t) (ht : B ≤ t) : s t = Nat.nth p (t-B) := ite_eq_right (by omega)
  have props (k : ℕ) : Nat.nth p k ∈ L ∧ B ≤ Nat.nth p k := Nat.nth_mem_of_infinite hi k
  have tailmem t (ht : B ≤ t) : s t ∈ L := (right t ht) ▸ (props _).1
  refine ⟨s, ⟨?_, ?_, ?_⟩, left, tailmem⟩
  · intro i j eq
    by_cases a : i < B <;> by_cases b : j < B
    · simpa [left i a,left j b] using eq
    · rw [left i a,right j (by omega)] at eq
      have := (props (j-B)).2
      omega
    · rw [right i (by omega),left j b] at eq
      have := (props (i-B)).2
      omega
    · rw [right i (by omega),right j (by omega)] at eq
      have := Nat.nth_injective hi eq
      omega
  · intro x hx
    by_cases h : x < B
    · exact ⟨x,left _ h⟩
    have fin : p x := ⟨hx,by omega⟩
    obtain ⟨k,hk⟩ := Nat.subset_range_nth (p := p) (show x ∈ Set.ofPred p from fin)
    exact ⟨B+k,by simpa [right _ (Nat.le_add_right B k)] using hk⟩
  · intro k
    refine ⟨k*B,fun n hn => ?_⟩
    have sub : errors s L n ⊆ Finset.range B := by
      intro t ht
      rw [Finset.mem_range]
      by_contra! late
      exact (Finset.mem_filter.mp ht).2 (tailmem t late)
    have bound : (errors s L n).card ≤ B := by simpa using Finset.card_le_card sub
    exact (Nat.mul_le_mul_left k bound).trans hn

theorem unbounded_mistakes {ι : Type*} (L : ι → Set ℕ) (inf : ∀ i, (L i).Infinite)
    (I : Finset ι) (finite : (core L I).Finite) (g : Generator) (m : ℕ) :
    ∃ i ∈ I, ∃ s n, Qualifies s (L i) ∧ (∀ t ≥ n, s t ∈ L i) ∧
      m ≤ (mistakes g s (L i) n).card := by
  classical
  have nonempty : I.Nonempty := by
    by_contra! emp
    have : core L I = Set.univ := by simp [core,emp]
    exact Set.infinite_univ (this ▸ finite)
  obtain ⟨b,hb⟩ := finite.bddAbove
  let B := b+1
  let T := I.card*m
  let rounds := Finset.Ico B (B+T)
  have bad (t : ℕ) (ht : t ∈ rounds) : ∃ i ∈ I, g.predict (history id t) ∉ L i := by
    by_contra! allgood
    have bound := hb (show g.predict (history id t) ∈ core L I from allgood)
    apply g.fresh (history id t)
    have hmin := (Finset.mem_Ico.mp ht).1
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr
      (Nat.lt_of_le_of_lt (show g.predict (history id t) ≤ b from bound) hmin),rfl⟩
  let pick (t : ℕ) := if ht : t ∈ rounds then (bad t ht).choose else nonempty.choose
  have inside (t) (ht : t ∈ rounds) : pick t ∈ I := by simpa [pick,ht] using (bad t ht).choose_spec.1
  have fails (t) (ht : t ∈ rounds) : g.predict (history id t) ∉ L (pick t) := by
    simpa [pick,ht] using (bad t ht).choose_spec.2
  obtain ⟨i,hi,hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    inside nonempty (show I.card*m ≤ rounds.card by simp [rounds,T])
  obtain ⟨s,qs,left,right⟩ := exhaustive_extension (L i) (inf i) (B+T)
  refine ⟨i,hi,s,B+T,qs,right,hcard.trans (Finset.card_le_card ?_)⟩
  intro t ht
  obtain ⟨r,e⟩ := Finset.mem_filter.mp ht
  have hlt := (Finset.mem_Ico.mp r).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,?_⟩
  have same : history s t = history id t := by
    apply List.map_congr_left
    intro x hx
    exact left x ((List.mem_range.mp hx).trans hlt)
  rw [same,← e]
  exact fails t r

/-- A finite cap per target on all exhaustive distinct streams with vanishing noise
exists exactly under the infinite finite-intersection property. -/
theorem characterization {ι : Type*} [Countable ι] (L : ι → Set ℕ) (inf : ∀ i, (L i).Infinite) :
    (∃ (g : Generator) (cap : ι → ℕ), ∀ i s, Qualifies s (L i) →
      ∀ n, (mistakes g s (L i) n).card ≤ cap i) ↔ ∀ I, (core L I).Infinite := by
  classical
  constructor
  · rintro ⟨g,cap,control⟩ I hfin
    obtain ⟨i,hi,s,n,ok,_,huge⟩ := unbounded_mistakes L inf I hfin g (I.sup cap+1)
    have bound := control i s ok n
    have small := Finset.le_sup (f := cap) hi
    omega
  · intro hit
    obtain ⟨g,cap,h⟩ := arbitrary_stream_upper L hit
    exact ⟨g,cap,fun i s _ n => h i s n⟩

end VanishingNoise
