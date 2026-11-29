module

public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Countable

@[expose] public section

section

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

end

section

namespace BoundedChoice
open Set
open scoped Classical
universe u

/-- Howard--Tachtsis partial choice on uncountable index sets. -/
def PartialChoice : Prop :=
  ∀ (J : Type u), ¬ Countable J → ∀ (C : J → Type u),
    (∀ x, Finite (C x)) → (∀ x, Nonempty (C x)) →
    ∃ S : Set J, ¬ Countable S ∧ Nonempty ((x : S) → C x.val)

/-- Finite choice, proved recursively on the length of the segment. -/
theorem finitePrefixes {B : ℕ → Type u} (ne : ∀ j, Nonempty (B j)) (i : ℕ) :
    Nonempty (Prefix B i) := by
  induction i with
  | zero =>
    obtain ⟨a⟩ := ne 0
    exact ⟨fun j => Fin.cases a (fun k => Fin.elim0 k) j⟩
  | succ i ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨a⟩ := ne (i+1)
    exact ⟨Fin.lastCases a p⟩

/-- An uncountable bounded-fiber disjoint union serves as an anchor for
partial choice on the finite products of any given target family. -/
theorem anchor (P : PartialChoice.{u}) (A B : ℕ → Type u) [∀ i, Finite (A i)]
    [∀ i, Finite (B i)] (n : ℕ) (size : ∀ i, Nat.card (A i) ≤ n)
    (unc : ¬ Countable (Sigma A)) (ne : ∀ j, Nonempty (B j)) : Nonempty ((j : ℕ) → B j) := by
  classical
  obtain ⟨S,uncS,⟨g⟩⟩ := P (Sigma A) unc (fun x => Prefix B x.1)
    (fun _ => inferInstance) (fun x => finitePrefixes ne x.1)
  let fiber (i : ℕ) := {a : A i // (⟨i,a⟩ : Sigma A) ∈ S}
  letI (i : ℕ) : Fintype (fiber i) := Fintype.ofFinite _
  let answers (i : ℕ) (a : fiber i) : Prefix B i := g ⟨⟨i,a.1⟩,a.2⟩
  let W (i : ℕ) := (Finset.univ : Finset (fiber i)).image (answers i)
  have mem (i : ℕ) (a : A i) (h : (⟨i,a⟩ : Sigma A) ∈ S) : i ∈ live W :=
    ⟨answers i ⟨a,h⟩,Finset.mem_image.mpr ⟨⟨a,h⟩,Finset.mem_univ _,rfl⟩⟩
  have levels : (live W).Infinite := by
    intro h
    haveI : Finite (live W) := h
    letI : Fintype (live W) := Fintype.ofFinite _
    letI (i : live W) : Fintype (A i.val) := Fintype.ofFinite _
    let emb (x : S) : (i : live W) × A i.val :=
      ⟨⟨x.val.1,mem _ _ x.property⟩,x.val.2⟩
    have inj : Function.Injective emb := by
      intro x y e
      exact Subtype.ext (congrArg (fun z : (i : live W) × A i.val => (⟨z.1.val,z.2⟩ : Sigma A)) e)
    haveI : Finite S := Finite.of_injective emb inj
    exact uncS inferInstance
  apply bounded_candidates n W levels
  intro i
  calc
    (W i).card ≤ (Finset.univ : Finset (fiber i)).card := Finset.card_image_le
    _ = Nat.card (fiber i) := by simp [Nat.card_eq_fintype_card]
    _ ≤ Nat.card (A i) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ ≤ n := size i

/-- Countability in the sense of an injection into the natural numbers. -/
theorem countable_union (P : PartialChoice.{u}) (A : ℕ → Type u) [∀ i, Finite (A i)]
    (n : ℕ) (size : ∀ i, Nat.card (A i) ≤ n) : Countable (Sigma A) := by
  classical
  by_contra unc
  let B (i : ℕ) := A i ↪ Fin n
  have ne (i : ℕ) : Nonempty (B i) := by
    letI := Fintype.ofFinite (A i)
    apply Function.Embedding.nonempty_of_card_le
    simpa [Nat.card_eq_fintype_card] using size i
  obtain ⟨e⟩ := anchor P A B n size unc ne
  let f (x : Sigma A) : ℕ × ℕ := (x.1,(e x.1 x.2).val)
  apply unc
  apply Function.Injective.countable (f := f)
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have first : i = j := congrArg Prod.fst h
  subst j
  have last : x = y := (e i).injective (Fin.ext (congrArg Prod.snd h))
  rw [last]

/-- The least natural code of a point in each nonempty fiber gives
a uniquely specified choice once the disjoint union has an injection. -/
theorem full_choice (P : PartialChoice.{u}) (A : ℕ → Type u) [∀ i, Finite (A i)]
    (n : ℕ) (size : ∀ i, Nat.card (A i) ≤ n) (ne : ∀ i, Nonempty (A i)) :
    Nonempty ((i : ℕ) → A i) := by
  classical
  haveI := countable_union P A n size
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Sigma A)
  have occurs (i : ℕ) : ∃ k : ℕ, ∃ a : A i, f ⟨i,a⟩ = k := by
    obtain ⟨a⟩ := ne i
    exact ⟨_,a,rfl⟩
  have one (i : ℕ) : ∃! a : A i, f ⟨i,a⟩ = Nat.find (occurs i) := by
    obtain ⟨a,ha⟩ := Nat.find_spec (occurs i)
    refine ⟨a,ha,fun b hb => ?_⟩
    exact sigma_mk_injective (inj (hb.trans ha.symm))
  exact ⟨fun i => (one i).exists.choose⟩

end BoundedChoice

end
