module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BohrSupport

abbrev Circle := AddCircle (1 : ℝ)

/-- An ideal on the natural numbers containing all finite sets. -/
structure Ideal where
  small : Set ℕ → Prop
  finite_mem : ∀ {s}, s.Finite → small s
  lower : ∀ {s t}, s ⊆ t → small t → small s
  join : ∀ {s t}, small s → small t → small (s ∪ t)
  proper : ¬ small Set.univ

def converges (I : Ideal) (a : ℕ → ℤ) : Prop :=
  ∀ (x : Circle) (ε : ℝ), 0 < ε → I.small {n | ε ≤ ‖a n • x‖}

def supportTest (I : Ideal) : Prop :=
  ∀ a : ℕ → ℤ, converges I a → I.small {n | a n ≠ 0}

/-- A positive-integer set is Bohr-small if it misses a basic
neighborhood given by finitely many circle coordinates and tolerances. -/
def smallBohr (s : Set ℕ+) : Prop :=
  ∃ L : List (Circle × {ε : ℝ // 0 < ε}), ∀ m ∈ s,
    ∃ p ∈ L, p.2.val ≤ ‖(m : ℕ) • p.1‖

/-- Katětov reduction to the ideal restricted to A. A total map can always
be used by assigning the positive integer one outside A. -/
def reduces (I : Ideal) (A : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ+, ∀ s, smallBohr s → I.small (A ∩ f ⁻¹' s)

theorem generators (I : Ideal) (A : Set ℕ) (f : ℕ → ℕ+) :
    (∀ s, smallBohr s → I.small (A ∩ f ⁻¹' s)) ↔
    ∀ (x : Circle) (ε : ℝ), 0 < ε → I.small (A ∩ {n | ε ≤ ‖(f n : ℕ) • x‖}) := by
  constructor
  · intro h x ε pos
    apply h {m | ε ≤ ‖(m : ℕ) • x‖}
    exact ⟨[(x, ⟨ε, pos⟩)], fun m hm => ⟨_, List.mem_cons_self, hm⟩⟩
  · intro h s hs
    obtain ⟨L, covers⟩ := hs
    let U (L : List (Circle × {ε : ℝ // 0 < ε})) : Set ℕ :=
      {n | n ∈ A ∧ ∃ p ∈ L, p.2.val ≤ ‖(f n : ℕ) • p.1‖}
    have small (l) : I.small (U l) := by
      induction l with
      | nil =>
        apply I.lower (t := ∅) _ (I.finite_mem Set.finite_empty)
        rintro n ⟨_,p,hp,_⟩
        cases hp
      | cons p ps ih =>
        apply I.lower _ (I.join (h p.1 _ p.2.property) ih)
        rintro n ⟨an,q,hq,bad⟩
        rcases List.mem_cons.mp hq with rfl | mem
        · exact Or.inl ⟨an,bad⟩
        · exact Or.inr ⟨an,q,mem,bad⟩
    exact I.lower (fun n hn => ⟨hn.1,covers _ hn.2⟩ : A ∩ f ⁻¹' s ⊆ U L) (small L)

theorem criterion (I : Ideal) : supportTest I ↔ ∀ A, ¬ I.small A → ¬ reduces I A := by
  classical
  constructor
  · intro test A large red
    obtain ⟨f,hf⟩ := red
    let a (n : ℕ) : ℤ := if n ∈ A then ((f n : ℕ) : ℤ) else 0
    have cv : converges I a := by
      intro x ε pos
      apply I.lower _ ((generators I A f).1 hf x ε pos)
      intro n hn
      change ε ≤ ‖a n • x‖ at hn
      by_cases mem : n ∈ A
      · exact ⟨mem,by simpa [a, mem] using hn⟩
      · simp [a,mem,not_le.mpr pos] at hn
    apply large
    apply I.lower _ (test a cv)
    intro n hn
    simp [a,hn,(f n).ne_zero]
  · intro no a cv
    by_contra large
    let A := {n | a n ≠ 0}
    let f (n : ℕ) : ℕ+ := if h : a n ≠ 0 then ⟨(a n).natAbs,Int.natAbs_pos.mpr h⟩ else 1
    apply no A large
    refine ⟨f,(generators I A f).2 ?_⟩
    intro x ε pos
    apply I.lower _ (cv x ε pos)
    rintro n ⟨hn,hbad⟩
    change a n ≠ 0 at hn
    simpa [f,hn] using hbad

end BohrSupport
