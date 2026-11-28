module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace PaddedDictionaries

/-- A finite binary word, represented by its length and the positions of its ones. -/
structure Word where
  size : ℕ
  ones : Finset ℤ
  valid : ∀ i ∈ ones, 0 ≤ i ∧ i < (size : ℤ)

theorem rev_valid (w : Word) :
    ∀ i ∈ w.ones.image (fun p => (w.size : ℤ)-1-p), 0 ≤ i ∧ i < (w.size : ℤ) :=
  fun _ hx => (Finset.mem_image.mp hx).elim fun i hi =>
    hi.2 ▸ ⟨sub_nonneg.mpr (Int.le_sub_one_of_lt (w.valid i hi.1).2),
      lt_of_le_of_lt (Int.sub_le_self _ (w.valid i hi.1).1) (Int.sub_one_lt_of_le le_rfl)⟩

def rev (w : Word) : Word where
  size := w.size
  ones := w.ones.image (fun i => (w.size : ℤ)-1-i)
  valid := rev_valid w

/-- No contiguous run of b+1 zeros fits within the word. -/
def Bounded (b : ℕ) (w : Word) : Prop :=
  ∀ j : ℤ, 0 ≤ j → j+b < w.size → ∃ i ∈ w.ones, j ≤ i ∧ i ≤ j+b

theorem bounded_rev (b : ℕ) (w : Word) : Bounded b (rev w) ↔ Bounded b w := by
  constructor
  · intro h j hj he
    obtain ⟨i,hi,lo,up⟩ := h ((w.size : ℤ)-1-j-b) (by omega) (by change _ < (w.size : ℤ); omega)
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨p,hp,by omega,by omega⟩
  · intro h j hj he
    change j+b < (w.size : ℤ) at he
    obtain ⟨i,hi,lo,up⟩ := h ((w.size : ℤ)-1-j-b) (by omega) (by omega)
    exact ⟨_,Finset.mem_image_of_mem _ hi,by omega,by omega⟩

def Occurs (w : Word) (t : Finset ℤ) (k : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < w.size → (i ∈ w.ones ↔ k+i ∈ t)

def Oriented (D : Set Word) (w : Word) : Prop := w ∈ D ∨ ∃ u ∈ D, rev u = w

/-- The binary word on [L,R) has exactly the ones of t. Leading and trailing
padding each have length at least b. -/
def Padded (b : ℕ) (t : Finset ℤ) (L R : ℤ) : Prop :=
  t.Nonempty ∧ ∀ i ∈ t, L+b ≤ i ∧ i < R-b

def hitsPadded (D : Set Word) (b : ℕ) : Prop :=
  ∀ t L R, Padded b t L R → ∃ w, Oriented D w ∧ ∃ k, L ≤ k ∧ k+w.size ≤ R ∧ Occurs w t k

def covers (D : Set Word) : Prop :=
  ∀ t : Finset ℤ, t.Nonempty → ∃ w, Oriented D w ∧ ∃ k, Occurs w t k

/-- Cut out the leftmost island at the first gap of length at least b. -/
theorem island {b : ℕ} (hb : 0 < b) (t : Finset ℤ) (ht : t.Nonempty) :
    ∃ u L R, Padded b u L R ∧
      (∀ i, L ≤ i → i < R → (i ∈ u ↔ i ∈ t)) ∧
      ∀ j, L ≤ j → j+b < R → ∃ i ∈ u, j ≤ i ∧ i ≤ j+b := by
  let a := t.min' ht
  have ha : a ∈ t := t.min'_mem ht
  let gap (n : ℕ) := ∀ i ∈ t, ¬ (a+n ≤ i ∧ i < a+n+b)
  have ex : ∃ n, gap n := by
    refine ⟨(t.max' ht-a+1).toNat,fun i hi h => ?_⟩
    have := t.le_max' i hi
    omega
  classical
  let n := Nat.find ex
  have hn : gap n := Nat.find_spec ex
  have pos : 0 < n := by
    by_contra! z
    exact hn a ha (by omega)
  let u := t.filter (· < a+n)
  have ain : a ∈ u := Finset.mem_filter.mpr ⟨ha,by omega⟩
  refine ⟨u,a-b,a+n+b,⟨⟨a,ain⟩,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hi
    have := t.min'_le i mem
    change t.min' ht ≤ i at this
    change t.min' ht - _ + _ ≤ i ∧ _
    omega
  · intro i _ hi
    constructor
    · intro m
      exact (Finset.mem_filter.mp m).1
    · intro m
      apply Finset.mem_filter.mpr
      exact ⟨m,by have := hn i m; omega⟩
  · intro j hj endj
    by_cases before : j ≤ a
    · exact ⟨a,ain,before,by omega⟩
    · have low : (j-a).toNat < n := by omega
      have ng := Nat.find_min ex low
      change ¬ ∀ i ∈ t, ¬ (a+(j-a).toNat ≤ i ∧ i < a+(j-a).toNat+b) at ng
      push Not at ng
      obtain ⟨i,mem,lo,up⟩ := ng
      exact ⟨i,Finset.mem_filter.mpr ⟨mem,by have := hn i mem; omega⟩,by omega,by omega⟩

theorem characterization (D : Set Word) {b : ℕ} (hb : 0 < b) :
    hitsPadded D b ↔ covers {w | w ∈ D ∧ Bounded b w} := by
  have orient (w : Word) : Oriented {v | v ∈ D ∧ Bounded b v} w ↔ Oriented D w ∧ Bounded b w := by
    constructor
    · rintro (⟨hd,hb'⟩ | ⟨u,⟨hu,bu⟩,rfl⟩)
      · exact ⟨Or.inl hd,hb'⟩
      · exact ⟨Or.inr ⟨u,hu,rfl⟩,(bounded_rev b u).mpr bu⟩
    · rintro ⟨(hd|⟨u,hu,rfl⟩),bw⟩
      · exact Or.inl ⟨hd,bw⟩
      · exact Or.inr ⟨u,⟨hu,(bounded_rev b u).mp bw⟩,rfl⟩
  constructor
  · intro hit t ht
    obtain ⟨u,L,R,pad,agree,small⟩ := island hb t ht
    obtain ⟨w,hd,k,lo,hi,occ⟩ := hit u L R pad
    refine ⟨w,(orient w).mpr ⟨hd,?_⟩,k,fun i h₁ h₂ => (occ i h₁ h₂).trans (agree _ (by omega) (by omega))⟩
    intro j hj endj
    obtain ⟨i,mem,le,up⟩ := small (k+j) (by omega) (by omega)
    exact ⟨i-k,(occ _ (by omega) (by omega)).mpr (by simpa using mem),by omega,by omega⟩
  · rintro cover t L R ⟨ht,pad⟩
    obtain ⟨w,hd,k,occ⟩ := cover t ht
    obtain ⟨hd,bounded⟩ := (orient w).mp hd
    by_cases active : w.ones.Nonempty
    · obtain ⟨j,hj⟩ := active
      have rangej := w.valid _ hj
      have interior := pad _ ((occ _ rangej.1 rangej.2).mp hj)
      refine ⟨w,hd,k,?_,?_,occ⟩
      · by_contra! outside
        obtain ⟨i,mem,lo,hi⟩ := bounded 0 (by omega) (by omega)
        have vi := w.valid _ mem
        have := pad _ ((occ _ vi.1 vi.2).mp mem)
        omega
      · by_contra! outside
        obtain ⟨i,mem,lo,hi⟩ := bounded ((w.size : ℤ)-b-1) (by omega) (by omega)
        have vi := w.valid _ mem
        have := pad _ ((occ _ vi.1 vi.2).mp mem)
        omega
    · have len : (w.size : ℤ) ≤ b := by
        by_contra! big
        obtain ⟨i,h,_,_⟩ := bounded 0 (by omega) (by omega)
        exact active ⟨i,h⟩
      obtain ⟨j,hj⟩ := ht
      have interior := pad j hj
      refine ⟨w,hd,L,le_rfl,by omega,?_⟩
      intro i lo hi
      constructor
      · intro h
        exact False.elim (active ⟨i,h⟩)
      · intro h
        have := pad _ h
        omega

end PaddedDictionaries
