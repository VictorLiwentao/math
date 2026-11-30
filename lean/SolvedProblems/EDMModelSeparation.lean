module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Countable.Small
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Range

@[expose] public section
noncomputable section

namespace DensitySeparation

section
namespace EDMRows

/-- A proper ideal containing the finite sets and meeting every infinite set
in an infinite member. All uses are in the ground universe of the model. -/
structure TallIdeal (A : Type*) where
  small : Set A → Prop
  down : ∀ {S T}, S ⊆ T → small T → small S
  union : ∀ {S T}, small S → small T → small (S ∪ T)
  finite : ∀ {S}, S.Finite → small S
  proper : ¬small Set.univ
  tall : ∀ {S}, S.Infinite → ∃ R ⊆ S, R.Infinite ∧ small R

namespace TallIdeal
variable {A : Type*} (I : TallIdeal A)

theorem infinite_complement {S : Set A} (h : I.small S) : Sᶜ.Infinite := by
  intro finite
  have := I.union h (I.finite finite)
  exact I.proper (by simpa using this)

theorem fresh_reserve {S : Set A} (h : I.small S) : ∃ R ⊆ Sᶜ, R.Infinite ∧ I.small R :=
  I.tall (I.infinite_complement h)
end TallIdeal

/-- The number of occupied positions in the initial interval [0,n). -/
noncomputable def initial (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (· ∈ S)

theorem mem_initial {S : Set ℕ} {x n : ℕ} : x ∈ initial S n ↔ x < n ∧ x ∈ S := by
  classical
  simp [initial]

noncomputable def count (S : Set ℕ) (n : ℕ) : ℕ := (initial S n).card

/-- The natural-density-zero criterion stated without real division. For each
positive k the frequency is eventually at most 1/k. -/
def DensityZero (S : Set ℕ) : Prop := ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * count S n ≤ n

theorem count_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : count S n ≤ count T n := by
  apply Finset.card_le_card
  exact fun _ hx => mem_initial.mpr ⟨(mem_initial.mp hx).1,h (mem_initial.mp hx).2⟩

theorem count_union (S T : Set ℕ) (n : ℕ) : count (S ∪ T) n ≤ count S n + count T n := by
  apply (Finset.card_le_card (t := initial S n ∪ initial T n) ?_).trans (Finset.card_union_le ..)
  intro a ha
  obtain ⟨lt,left|right⟩ := mem_initial.mp ha
  · exact Finset.mem_union_left _ (mem_initial.mpr ⟨lt,left⟩)
  · exact Finset.mem_union_right _ (mem_initial.mpr ⟨lt,right⟩)

theorem density_finite {S : Set ℕ} (h : S.Finite) : DensityZero S := by
  classical
  intro k
  refine ⟨k*h.toFinset.card, fun n hn => (Nat.mul_le_mul_left k (Finset.card_le_card ?_)).trans hn⟩
  intro x hx
  exact h.mem_toFinset.mpr (mem_initial.mp hx).2

theorem density_union {S T : Set ℕ} (hs : DensityZero S) (ht : DensityZero T) :
    DensityZero (S ∪ T) := by
  intro k
  obtain ⟨N,l⟩ := hs (k+k)
  obtain ⟨M,r⟩ := ht (k+k)
  refine ⟨max N M,fun n hn => ?_⟩
  have hl := l n ((le_max_left _ _).trans hn)
  have hr := r n ((le_max_right _ _).trans hn)
  rw [Nat.add_mul] at hl hr
  apply (Nat.mul_le_mul_left k (count_union S T n)).trans
  rw [Nat.mul_add]
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  rw [Nat.two_mul,Nat.two_mul]
  exact (show (k*count S n + k*count T n)+(k*count S n + k*count T n) =
    (k*count S n+k*count S n)+(k*count T n+k*count T n) by ac_rfl).le.trans (Nat.add_le_add hl hr)

theorem density_tall {S : Set ℕ} (h : S.Infinite) :
    ∃ R ⊆ S, R.Infinite ∧ DensityZero R := by
  classical
  let next (x : ℕ) := (h.exists_gt x).choose
  have spec (x : ℕ) : next x ∈ S ∧ x < next x := (h.exists_gt x).choose_spec
  let f : ℕ → ℕ := Nat.rec (next 1) (fun n prev => next (max prev ((n+2)^2)))
  have mem (j) : f j ∈ S := by cases j <;> exact (spec _).1
  have grow : StrictMono f := strictMono_nat_of_lt_succ (fun n => (le_max_left _ _).trans_lt (spec _).2)
  have square (j) : (j+1)^2 ≤ f j := by
    cases j with
    | zero => exact (spec 1).2.le
    | succ j => exact (le_max_right _ _).trans (spec _).2.le
  refine ⟨Set.range f,Set.range_subset_iff.mpr mem, Set.infinite_range_of_injective grow.injective,?_⟩
  intro k
  refine ⟨k^2,fun n hn => ?_⟩
  have cover : initial (Set.range f) n ⊆ (Finset.range n.sqrt).image f := by
    intro x hx
    obtain ⟨hx,⟨j,rfl⟩⟩ := mem_initial.mp hx
    have le := Nat.le_sqrt'.mpr ((square j).trans hx.le)
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr le)
  have bound : count (Set.range f) n ≤ n.sqrt := by
    exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  exact (Nat.mul_le_mul (Nat.le_sqrt'.mpr hn) bound).trans (Nat.sqrt_le _)

theorem density_proper : ¬DensityZero Set.univ := by
  intro h
  obtain ⟨N,hN⟩ := h 2
  have t := hN (N+1) (Nat.le_succ _)
  have c : count Set.univ (N+1) = N+1 := by simp [count,initial]
  rw [c,Nat.two_mul] at t
  exact (Nat.lt_add_of_pos_right (Nat.zero_lt_succ N)).not_ge t

/-- Asymptotic density zero gives the concrete tall proper ideal used in the paper. -/
def densityIdeal : TallIdeal ℕ where
  small := DensityZero
  down h ht k := by
    obtain ⟨N,hN⟩ := ht k
    exact ⟨N,fun n hn => (Nat.mul_le_mul_left k (count_mono h n)).trans (hN _ hn)⟩
  union := density_union
  finite := density_finite
  proper := density_proper
  tall := density_tall

end EDMRows
end

section
namespace EDMRows
variable (I : TallIdeal ℕ)

abbrev Atom := ℕ × ℕ
abbrev Support := ℕ → Set ℕ

def moved (g : Equiv.Perm ℕ) : Set ℕ := {a | g a ≠ a}

/-- Permutations with small moved set form the group acting on one row. -/
def rowGroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | I.small (moved g)}
  one_mem' := by simpa [moved] using I.finite Set.finite_empty
  mul_mem' := by
    intro g h hg hh
    apply I.down _ (I.union hg hh)
    intro a ha
    by_contra! hn
    have h1 : g a = a := Classical.byContradiction (fun h => hn (Or.inl h))
    have h2 : h a = a := Classical.byContradiction (fun h => hn (Or.inr h))
    exact ha (by simp [h1,h2])
  inv_mem' := by
    intro g hg
    apply I.down _ hg
    intro a ha h
    exact ha (g.injective (by simp [h]))

/-- The full direct product, allowing independent permutations in infinitely
many rows, subject only to the small-moved-set condition in each row. -/
abbrev Group := ℕ → rowGroup I

instance : MulAction (Group I) Atom where
  smul := fun g a => (a.1,(g a.1).val a.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def Admissible (E : Support) : Prop := {n | ¬I.small (E n)}.Finite

def Fixes (g : Group I) (E : Support) : Prop := ∀ n a, a ∈ E n → (g n).val a = a

def Supports {V : Type*} [MulAction (Group I) V] (E : Support) (v : V) : Prop :=
  ∀ g : Group I, Fixes I g E → g • v = v

def FamilySupported {J V : Type*} [MulAction (Group I) V] (f : J → V) : Prop :=
  ∃ E : Support, Admissible I E ∧ ∀ j, Supports I E (f j)

def InternalInjection (f : Atom → ℕ) : Prop :=
  Function.Injective f ∧ ∃ E : Support, Admissible I E ∧
    ∀ (g : Group I), Fixes I g E → ∀ a, f (g • a) = f a

def row (n : ℕ) : Set Atom := {a | a.1 = n}

theorem small_swap (a b : ℕ) : Equiv.swap a b ∈ rowGroup I := by
  apply I.down (T := {a,b}) _ (I.finite ((Set.finite_singleton b).insert a))
  intro x hx
  by_contra! h
  have xa : x ≠ a := fun e => h (by simp [e])
  have xb : x ≠ b := fun e => h (by simp [e])
  exact hx (Equiv.swap_apply_of_ne_of_ne xa xb)

/-- A single transposition extended by the identity on every other row. -/
def swapAt (n a b : ℕ) (m : ℕ) : rowGroup I :=
  if m = n then ⟨Equiv.swap a b,small_swap I a b⟩ else 1

theorem swapAt_fixes (E : Support) {n a b : ℕ} (ha : a ∉ E n) (hb : b ∉ E n) :
    Fixes I (swapAt I n a b) E := by
  intro m z hz
  by_cases eq : m = n
  · subst m
    have aa : z ≠ a := fun e => ha (e ▸ hz)
    have bb : z ≠ b := fun e => hb (e ▸ hz)
    simpa [swapAt] using Equiv.swap_apply_of_ne_of_ne aa bb
  · simp [swapAt,eq]

theorem separates {f : Atom → ℕ} (h : InternalInjection I f) : False := by
  classical
  obtain ⟨inj,E,finite,fix⟩ := h
  have residual : ∃ n, I.small (E n) := by
    by_contra! all
    exact Set.infinite_univ (α := ℕ) (finite.subset (fun n _ => all n))
  obtain ⟨n,hn⟩ := residual
  obtain ⟨a,ha⟩ := (I.infinite_complement hn).nonempty
  obtain ⟨b,hb,bne⟩ := (I.infinite_complement hn).exists_gt a
  let g := swapAt I n a b
  have hmove : g • (n,a) = (n,b) := by change (n, (swapAt I n a b n).val a) = _; simp [swapAt]
  have eq := inj (fix g (swapAt_fixes I E ha hb) (n,a))
  exact bne.ne' (congrArg Prod.snd (hmove.symm.trans eq))

theorem row_enumerable (n : ℕ) : ∃ f : ℕ → Atom, Function.Injective f ∧
    Set.range f = row n ∧ FamilySupported I f := by
  let f (a : ℕ) := (n,a)
  have ran : Set.range f = row n := by ext ⟨m,a⟩; exact ⟨fun ⟨b,h⟩ => (congrArg Prod.fst h).symm,
    fun h => ⟨a,Prod.ext h.symm rfl⟩⟩
  let E (m : ℕ) : Set ℕ := if m = n then Set.univ else ∅
  have ok : Admissible I E := by
    apply (Set.finite_singleton n).subset
    intro m hm
    change m = n
    by_contra ne
    exact hm (by simpa [E,ne] using I.finite Set.finite_empty)
  refine ⟨f,fun _ _ e => congrArg Prod.snd e,ran,E,ok,fun a g h => ?_⟩
  exact Prod.ext rfl (h n a (by simp [E]))

/-- In the concrete density-zero support model the atom set is the disjoint
union of the invariant, internally denumerable rows. It has no supported
injection into the trivial natural-number sort. -/
theorem density_row_counterexample :
    (∀ (g : Group densityIdeal) n a, g • a ∈ row n ↔ a ∈ row n) ∧
    (Set.univ = ⋃ n, row n) ∧ (∀ n m, n ≠ m → Disjoint (row n) (row m)) ∧
    (∀ n, ∃ f : ℕ → Atom, Function.Injective f ∧ Set.range f = row n ∧ FamilySupported densityIdeal f) ∧
    ¬ ∃ f : Atom → ℕ, InternalInjection densityIdeal f := by
  refine ⟨fun _ _ _ => Iff.rfl, ?_, ?_, row_enumerable densityIdeal,fun ⟨_,h⟩ => separates _ h⟩
  · ext a
    exact ⟨fun _ => Set.mem_iUnion.mpr ⟨a.1,rfl⟩,fun _ => Set.mem_univ _⟩
  · intro n m ne
    exact Set.disjoint_left.mpr (fun a (ha : a.1 = n) (hb : a.1 = m) => ne (ha.symm.trans hb))

end EDMRows
end

section
namespace EDMRows
variable {A : Type*}

/-- Swap every point of D with its distinct image outside D, fixing the rest. -/
noncomputable def exchangeFun (D : Set A) (e : D ↪ A) (x : A) : A := by
  classical
  exact if hx : x ∈ D then e ⟨x,hx⟩ else if hr : x ∈ Set.range e then hr.choose.val else x

theorem exchange_left {D : Set A} (e : D ↪ A) (a : D) : exchangeFun D e a.val = e a :=
  dite_eq_left a.property

theorem exchange_right {D : Set A} (e : D ↪ A) (fresh : ∀ a, e a ∉ D) (a : D) :
    exchangeFun D e (e a) = a.val := by
  classical
  have hr : e a ∈ Set.range e := ⟨a,rfl⟩
  unfold exchangeFun
  rw [dite_eq_right (fresh a),dite_eq_left hr]
  exact congrArg Subtype.val (e.injective hr.choose_spec)

theorem exchange_outside {D : Set A} (e : D ↪ A) {x : A} (hd : x ∉ D) (hr : x ∉ Set.range e) :
    exchangeFun D e x = x := by classical exact (dite_eq_right hd).trans (dite_eq_right hr)

theorem exchange_involutive {D : Set A} (e : D ↪ A) (fresh : ∀ a, e a ∉ D) :
    Function.Involutive (exchangeFun D e) := by
  classical
  intro x
  by_cases h : x ∈ D
  · exact (congrArg (exchangeFun D e) (exchange_left e ⟨x,h⟩)).trans (exchange_right e fresh _)
  by_cases hr : x ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hr
    rw [exchange_right e fresh a,exchange_left]
  · rw [exchange_outside e h hr,exchange_outside e h hr]

noncomputable def exchange {D : Set A} (e : D ↪ A) (fresh : ∀ a, e a ∉ D) : Equiv.Perm A :=
  (exchange_involutive e fresh).toPerm _

variable {I : TallIdeal ℕ}

/-- For two small row supports, conjugation by a permutation fixing T moves
the entire part S∖T off the moved set of g. -/
private theorem clear_row {S T : Set ℕ} (hs : I.small S) (ht : I.small T) (g : rowGroup I)
    (overlap : ∀ a ∈ S ∩ T, g.val a = a) :
    ∃ τ : rowGroup I, (∀ a ∈ T, τ.val a = a) ∧ ∀ a ∈ S, g.val (τ.val a) = τ.val a := by
  classical
  let D := S \ T
  let avoid := (S ∪ T) ∪ moved g.val
  have small : I.small avoid := I.union (I.union hs ht) g.property
  obtain ⟨R,empty,inf,hr⟩ := I.fresh_reserve small
  let := inf.to_subtype
  let embed := Infinite.natEmbedding R
  let e : D ↪ ℕ := ⟨fun a => (embed a.val).val,fun a b h => Subtype.ext (embed.injective (Subtype.ext h))⟩
  have inside (a : D) : e a ∈ R := (embed a.val).property
  have fresh (a : D) : e a ∉ D := fun hd => empty (inside a) (Or.inl (Or.inl hd.1))
  let σ := exchange e fresh
  have permitted : σ ∈ rowGroup I := by
    apply I.down (T := S ∪ R) _ (I.union hs hr)
    intro x hx
    by_contra outside
    have hd : x ∉ D := fun hh => outside (Or.inl hh.1)
    have no : x ∉ Set.range e := fun ⟨a,ha⟩ => outside (Or.inr (ha ▸ inside a))
    exact hx (exchange_outside _ hd no)
  refine ⟨⟨σ,permitted⟩,?_,?_⟩
  · intro a ha
    exact exchange_outside e (fun h => h.2 ha)
      (fun ⟨b,eq⟩ => empty (inside b) (Or.inl (Or.inr (eq ▸ ha))))
  · intro a ha
    by_cases inT : a ∈ T
    · have eq : σ a = a := exchange_outside e (fun hd => hd.2 inT)
        (fun ⟨b,eq⟩ => empty (inside b) (Or.inl (Or.inr (eq ▸ inT))))
      rw [eq]
      exact overlap a ⟨ha,inT⟩
    · let b : D := ⟨a,ha,inT⟩
      have eq : σ a = e b := exchange_left e b
      rw [eq]
      exact Classical.byContradiction (fun moved' => empty (inside b) (Or.inr moved'))

/-- Intersect two supports when each pair of row sections is either small or
identical. This includes the paper's common full exceptional rows. The three
factors of a permutation are assembled simultaneously in the full product. -/
theorem supports_intersection {V : Type*} [MulAction (Group I) V] (x : V) (S T : Support)
    (sections : ∀ n, S n = T n ∨ I.small (S n) ∧ I.small (T n))
    (hs : Supports I S x) (ht : Supports I T x) : Supports I (fun n => S n ∩ T n) x := by
  classical
  intro g fix
  have section' (n : ℕ) : ∃ τ : rowGroup I, (∀ a ∈ T n, τ.val a = a) ∧
      ∀ a ∈ S n, (g n).val (τ.val a) = τ.val a := by
    rcases sections n with eq | ⟨s,t⟩
    · exact ⟨1,fun _ _ => rfl,fun a ha => fix n a ⟨ha,eq ▸ ha⟩⟩
    · exact clear_row s t _ (fix n)
  choose τ τT inner using section'
  have fixx := ht τ τT
  have fx : Fixes I (τ⁻¹ * g * τ) S := by
    intro n a ha
    change (τ n).val.symm ((g n).val ((τ n).val a)) = a
    rw [inner n a ha,(τ n).val.symm_apply_apply]
  have eq := congrArg (fun y => τ • y) (hs _ fx)
  simpa only [mul_smul,smul_inv_smul,fixx] using eq

end EDMRows
end

section
open Set Function
namespace EDMIndex

variable {A V : Type*} [Countable A] [MulAction (Equiv.Perm A) V]

def Supported (E : Set A) (x : V) : Prop :=
  ∀ g : Equiv.Perm A, (∀ a ∈ E, g a = a) → g • x = x

theorem transport {E : Set A} {x : V} (h : Supported E x) (p : Equiv.Perm A) :
    Supported (p '' E) (p • x) := by
  intro g fix
  have eq := h (p⁻¹ * g * p) (fun a ha => by
    change p.symm (g (p a)) = a
    rw [fix _ ⟨a,ha,rfl⟩,p.symm_apply_apply])
  simpa only [mul_smul,smul_inv_smul] using congrArg (fun z => p • z) eq

private theorem with_reserve {E T R : Set A} {x : V} (left : Supported E x)
    (right : Supported T x) (g : Equiv.Perm A) (base : ∀ a ∈ E ∩ T, g a = a)
    (inf : R.Infinite) (away : ∀ a ∈ R, a ∉ E ∧ a ∉ T) (idle : ∀ a ∈ R, g a = a) :
    g • x = x := by
  classical
  let D := E \ T
  letI := inf.to_subtype
  let i := (nonempty_embedding_nat D).some.trans (Infinite.natEmbedding R)
  let e := i.trans (Function.Embedding.subtype R)
  have inside (a : D) : e a ∈ R := (i a).property
  have fresh (a : D) : e a ∉ D := fun h => (away _ (inside a)).1 h.1
  let p := EDMRows.exchange e fresh
  have pt (a : A) (ha : a ∈ T) : p a = a :=
    EDMRows.exchange_outside e (fun hd => hd.2 ha) (fun ⟨b,eq⟩ => (away _ (inside b)).2 (eq ▸ ha))
  have pe (a : A) (ha : a ∈ E) : g (p a) = p a := by
    by_cases ht : a ∈ T
    · rw [pt a ht,base a ⟨ha,ht⟩]
    · have eq : p a = e ⟨a,ha,ht⟩ := EDMRows.exchange_left e ⟨a,ha,ht⟩
      rw [eq]; exact idle _ (inside _)
  have eq := left (p⁻¹ * g * p) (fun a ha => by
    change p.symm (g (p a)) = a
    rw [pe a ha,p.symm_apply_apply])
  simpa only [mul_smul,smul_inv_smul,right p pt] using congrArg (fun z => p • z) eq

private theorem split_reserves (g : Equiv.Perm A) {C : Set A} (inf : C.Infinite)
    (moved : ∀ a ∈ C, g a ≠ a) :
    ∃ R T : Set A, R.Infinite ∧ T.Infinite ∧ R ⊆ C ∧ T ⊆ C ∧
      (∀ a ∈ R, g a ∉ R) ∧ (∀ a ∈ T, a ∉ R ∧ a ∉ g '' R) := by
  classical
  let rel (a b : A) := b ≠ a ∧ b ≠ g a ∧ g b ≠ a
  have next (s : Finset A) (_ : ∀ a ∈ s, a ∈ C) : ∃ b, b ∈ C ∧ ∀ a ∈ s, rel a b := by
    let bad := s ∪ s.image g ∪ s.image g.symm
    obtain ⟨b,hb,good⟩ := inf.exists_notMem_finset bad
    refine ⟨b,hb,fun a ha => ⟨fun eq => good ?_,fun eq => good ?_,fun eq => good ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (eq ▸ ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (eq ▸ Finset.mem_image_of_mem _ ha))
    · have e : b = g.symm a := (g.symm_apply_eq.mpr eq.symm).symm
      exact Finset.mem_union_right _ (e ▸ Finset.mem_image_of_mem _ ha)
  obtain ⟨f,fc,pair⟩ := exists_seq_of_forall_finset_exists (· ∈ C) rel next
  have inj : Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hij | h | hji
    · exact ((pair i j hij).1 h.symm).elim
    · exact h
    · exact ((pair j i hji).1 h).elim
  have dis (i j : ℕ) : g (f i) ≠ f j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (pair i j lt).2.1.symm
    · exact eq ▸ moved _ (fc i)
    · exact (pair j i gt).2.2
  let ev (n : ℕ) := f (2*n)
  let od (n : ℕ) := f (2*n+1)
  refine ⟨range ev,range od,Set.infinite_range_of_injective (f := ev) (fun _ _ h => by
    have := inj h; omega),Set.infinite_range_of_injective (f := od) (fun _ _ h => by
    have := inj h; omega),?_,?_,?_,?_⟩
  · rintro _ ⟨n,rfl⟩; exact fc _
  · rintro _ ⟨n,rfl⟩; exact fc _
  · rintro _ ⟨n,rfl⟩ ⟨m,h⟩; exact dis _ _ h.symm
  · rintro _ ⟨n,rfl⟩
    constructor
    · rintro ⟨m,h⟩; have := inj h; omega
    · rintro ⟨_,⟨m,rfl⟩,h⟩; exact dis _ _ h

/-- Two supports intersect whenever their union leaves infinitely many spare atoms. -/
theorem intersect {E T : Set A} {x : V} (left : Supported E x) (right : Supported T x)
    (space : (E ∪ T)ᶜ.Infinite) : Supported (E ∩ T) x := by
  classical
  intro g base
  let C := (E ∪ T)ᶜ
  let fixed := {a : A | a ∈ C ∧ g a = a}
  have away {a : A} (ha : a ∈ C) : a ∉ E ∧ a ∉ T := not_or.mp ha
  by_cases idle : fixed.Infinite
  · exact with_reserve left right g base idle (fun _ h => away h.1) (fun _ h => h.2)
  have many := space.sdiff (Set.not_infinite.mp idle)
  obtain ⟨R,T',ir,it,rc,tc,rr,awayT⟩ := split_reserves g many
    (fun a h eq => h.2 ⟨h.1,eq⟩)
  let e : R ↪ A := (Function.Embedding.subtype R).trans g.toEmbedding
  let k := EDMRows.exchange e (fun a => rr a a.property)
  have atR (a : A) (ha : a ∈ R) : k a = g a := EDMRows.exchange_left e ⟨a,ha⟩
  have kg (a : A) (ha : a ∈ E ∩ T) : k a = a := by
    apply EDMRows.exchange_outside e (fun h => (away (rc h).1).1 ha.1)
    rintro ⟨b,h⟩
    have eq : (b : A) = a := g.injective (h.trans (base a ha).symm)
    exact (away (rc b.property).1).1 (eq ▸ ha.1)
  have kx := with_reserve left right k kg it (fun _ h => away (tc h).1) (fun a ha =>
    EDMRows.exchange_outside e (awayT a ha).1 (fun ⟨b,eq⟩ => (awayT a ha).2 ⟨b,b.property,eq⟩))
  have rem := with_reserve left right (k⁻¹*g) (fun a ha => by
    change k.symm (g a) = a
    exact k.symm_apply_eq.mpr ((base a ha).trans (kg a ha).symm)) ir (fun _ h => away (rc h).1)
    (fun a ha => by change k.symm (g a) = a; rw [← atR _ ha,k.symm_apply_apply])
  simpa only [mul_smul,smul_inv_smul,kx] using congrArg (fun z => k • z) rem

end EDMIndex
end

section
open Set Function
namespace EDMIndex

abbrev Cell := ℕ × ℤ × ℕ
abbrev Space := ℕ × Cell

def along {A B : Type*} (f : A → Equiv.Perm B) : Equiv.Perm (A × B) where
  toFun p := (p.1, f p.1 p.2)
  invFun p := (p.1, (f p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def ActsOn {A B : Type*} (p : Equiv.Perm (A × B)) (i : A) (f : Equiv.Perm B) : Prop :=
  ∀ b, p (i,b) = (i,f b)

theorem ActsOn.inv {A B : Type*} {p : Equiv.Perm (A × B)} {i : A} {f : Equiv.Perm B}
    (h : ActsOn p i f) : ActsOn p⁻¹ i f⁻¹ := by
  intro b
  apply p.injective
  simpa using (h (f.symm b)).symm

theorem ActsOn.mul {A B : Type*} {p q : Equiv.Perm (A × B)} {i : A} {f g : Equiv.Perm B}
    (hp : ActsOn p i f) (hq : ActsOn q i g) : ActsOn (p*q) i (f*g) := by
  intro b
  change p (q (i,b)) = _
  rw [hq,hp]; rfl

theorem ActsOn.away {A B : Type*} {p : Equiv.Perm (A × B)} {i : A} {f : Equiv.Perm B}
    (h : ActsOn p i f) {z : A × B} (hz : z.1 ≠ i) : (p z).1 ≠ i := by
  intro bad
  have e : p z = (i, (p z).2) := Prod.ext bad rfl
  have back := h (f.symm (p z).2)
  rw [f.apply_symm_apply] at back
  exact hz (congrArg Prod.fst (p.injective (e.trans back.symm)))

variable {V : Type*} [MulAction (Equiv.Perm Space) V]

/-- A countable orbit cannot omit a prescribed local permutation on every
row: choosing the omissions independently produces a new orbit point. -/
theorem full_row (x : V) (hc : Countable (MulAction.orbit (Equiv.Perm Space) x)) :
    ∃ i : ℕ, ∀ f : Equiv.Perm Cell, ∃ p : Equiv.Perm Space, p • x = x ∧ ActsOn p i f := by
  classical
  let O := MulAction.orbit (Equiv.Perm Space) x
  letI : Countable O := hc
  letI : Nonempty O := ⟨⟨x,1,one_smul _ _⟩⟩
  obtain ⟨enum,surj⟩ := exists_surjective_nat O
  have full : ∃ i : ℕ, ∀ f : Equiv.Perm Cell,
      ∃ p : Equiv.Perm Space, p • x = (enum i).val ∧ ActsOn p i f := by
    by_contra! bad
    choose f no using bad
    let p := along f
    obtain ⟨i,eq⟩ := surj ⟨p • x,p,rfl⟩
    exact no i p (congrArg Subtype.val eq).symm (fun _ => rfl)
  obtain ⟨i,full⟩ := full
  obtain ⟨p,px,hp⟩ := full 1
  refine ⟨i,fun f => ?_⟩
  obtain ⟨q,qx,hq⟩ := full f
  exact ⟨p⁻¹*q,by simp only [mul_smul,qx,← px,inv_smul_smul],by simpa using hp.inv.mul hq⟩

def shift (z : ℤ) : Equiv.Perm (ℤ × ℕ) where
  toFun p := (p.1 + z,p.2)
  invFun p := (p.1 - z,p.2)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def columnShift (i : ℕ) (s : Set ℕ) : Equiv.Perm Space := by
  classical
  exact along fun m => if m = i then along (fun j => shift (if j ∈ s then 1 else 0)) else 1

def splitPerm (j : ℕ) (f : Equiv.Perm ℕ) : Equiv.Perm Cell :=
  along fun m => along fun z => if m=j ∧ z<0 then f else 1

def slicePerm (i j : ℕ) (f : Equiv.Perm ℕ) : Equiv.Perm Space :=
  along fun r => along fun m => along fun z => if r=i ∧ m=j ∧ z=0 then f else 1

/-- The stabilizer of a point in a countable orbit contains every permutation
of one infinite coordinate slice, acting identically off the slice. -/
theorem fixed_slice (x : V) (hc : Countable (MulAction.orbit (Equiv.Perm Space) x)) :
    ∃ i j, ∀ f : Equiv.Perm ℕ, slicePerm i j f • x = x := by
  classical
  obtain ⟨i,full⟩ := full_row x hc
  let v (s : Set ℕ) : MulAction.orbit (Equiv.Perm Space) x := ⟨columnShift i s • x,_,rfl⟩
  letI := hc
  let embed := (nonempty_embedding_nat (MulAction.orbit (Equiv.Perm Space) x)).some
  have no : ¬Injective v := fun inj => Function.cantor_injective (embed ∘ v) (embed.injective.comp inj)
  obtain ⟨s,t,eq,ne⟩ := Function.not_injective_iff.mp no
  have pick : ∃ s t : Set ℕ, v s = v t ∧ ∃ j, j ∈ t ∧ j ∉ s := by
    by_cases sub : t ⊆ s
    · obtain ⟨j,hs,ht⟩ := Set.not_subset.mp (fun h => ne (Set.Subset.antisymm h sub))
      exact ⟨t,s,eq.symm,j,hs,ht⟩
    · obtain ⟨j,ht,hs⟩ := Set.not_subset.mp sub
      exact ⟨s,t,eq,j,ht,hs⟩
  obtain ⟨a,b,ab,j,jb,ja⟩ := pick
  let h := (columnShift i a)⁻¹ * columnShift i b
  have hx : h • x = x := by
    have eq : columnShift i a • x = columnShift i b • x := congrArg Subtype.val ab
    simp only [h,mul_smul,← eq,inv_smul_smul]
  let d (m : ℕ) : ℤ := (if m ∈ b then 1 else 0) - (if m ∈ a then 1 else 0)
  have dj : d j = 1 := by simp [d,jb,ja]
  have hi : ActsOn h i (along fun m => shift (d m)) := by
    rintro ⟨m,z,n⟩
    simp [h,columnShift,along,shift,d,Equiv.Perm.mul_apply,sub_eq_add_neg,add_assoc]
  have outside (z : Space) (hz : z.1 ≠ i) : h z = z := by
    rcases z with ⟨r,z⟩
    simp [h,columnShift,along,Equiv.Perm.mul_apply,show r ≠ i from hz] <;> rfl
  have outsideInv (z : Space) (hz : z.1 ≠ i) : h⁻¹ z = z := h.injective (by
    change h (h.symm z) = h z; rw [h.apply_symm_apply,outside _ hz])
  refine ⟨i,j,fun f => ?_⟩
  obtain ⟨p,px,pi⟩ := full (splitPerm j f)
  let comm := h*p*h⁻¹*p⁻¹
  have fix : comm • x = x := by
    have hp' : p⁻¹ • x = x := by simpa only [inv_smul_smul] using congrArg (fun y => p⁻¹ • y) px.symm
    have hh' : h⁻¹ • x = x := by simpa only [inv_smul_smul] using congrArg (fun y => h⁻¹ • y) hx.symm
    simp only [comm,mul_smul,hh',hp',px,hx]
  have ce : comm = slicePerm i j f := by
    apply Equiv.ext
    intro z
    rcases z with ⟨r,m,z,n⟩
    by_cases hr : r=i
    · subst r
      have block := (((hi.mul pi).mul hi.inv).mul pi.inv) (m,z,n)
      change comm _ = _ at block
      rw [block]
      by_cases hm : m=j
      · subst m
        rcases lt_trichotomy z 0 with neg | zero | pos
        · have zz : z-1<0 := by omega
          simp [slicePerm,splitPerm,along,shift,Equiv.Perm.mul_apply,neg,ne_of_lt neg,dj,zz]
        · subst z
          simp [slicePerm,splitPerm,along,shift,Equiv.Perm.mul_apply,dj] <;> rfl
        · have hn : ¬ z-1<0 := by omega
          simp [slicePerm,splitPerm,along,shift,Equiv.Perm.mul_apply,not_lt_of_ge pos.le,ne_of_gt pos,dj,hn]
      · simp [slicePerm,splitPerm,along,shift,Equiv.Perm.mul_apply,hm]
    · change h (p (h⁻¹ (p⁻¹ (r,m,z,n)))) = _
      rw [outsideInv _ (pi.inv.away hr)]
      change h (p (p.symm (r,m,z,n))) = _
      rw [p.apply_symm_apply,outside _ hr]
      simp [slicePerm,along,hr]
  simpa only [ce] using fix

end EDMIndex
end

section
namespace EDMRows
variable {I : TallIdeal ℕ}

noncomputable def extendRow (R : Set ℕ) (small : I.small R) : Equiv.Perm R →* rowGroup I := by
  let j := Function.Embedding.subtype R
  let f := Equiv.Perm.viaEmbeddingHom j
  apply f.codRestrict (rowGroup I)
  intro σ
  apply I.down _ small
  intro a moved'
  by_contra outside
  have hr : a ∉ Set.range j := fun ⟨b,eq⟩ => outside (eq ▸ b.property)
  exact moved' (σ.viaEmbedding_apply_of_notMem j a hr)

theorem extendRow_mem (R : Set ℕ) (hr : I.small R) (σ : Equiv.Perm R) (r : R) :
    (extendRow R hr σ).val r.val = (σ r).val :=
  σ.viaEmbedding_apply (Function.Embedding.subtype R) r

theorem unchanged {R : Set ℕ} (g : rowGroup I) (local' : moved g.val ⊆ R) {a : ℕ}
    (out : a ∉ R) : g.val a = a := Classical.byContradiction (fun h => out (local' h))

theorem stays {R : Set ℕ} (g : rowGroup I) (local' : moved g.val ⊆ R) (a : ℕ) :
    g.val a ∈ R ↔ a ∈ R := by
  constructor
  · intro h
    exact Classical.byContradiction (fun out => out (unchanged g local' out ▸ h))
  · intro h
    by_contra out
    have eq : g.val a = a := g.val.injective (unchanged g local' out)
    exact out (eq.symm ▸ h)

theorem local_lifts (R : Set ℕ) (hr : I.small R) (g : rowGroup I) (local' : moved g.val ⊆ R) :
    ∃ σ : Equiv.Perm R, extendRow R hr σ = g := by
  classical
  let σ := g.val.subtypePerm (stays g local')
  refine ⟨σ,Subtype.ext (Equiv.ext (fun a => ?_))⟩
  by_cases h : a ∈ R
  · exact extendRow_mem R hr σ ⟨a,h⟩
  · exact (σ.viaEmbedding_apply_of_notMem (Function.Embedding.subtype R) a
      (fun ⟨b,eq⟩ => h (eq ▸ b.property))).trans (unchanged g local' h).symm

/-- The countable-orbit consequence of the Dixon–Neumann–Thomas small-index
theorem for the full symmetric group on a countably infinite set. -/
def SmallIndexStatement.{v} : Prop :=
  ∀ (R : Set ℕ), R.Infinite → ∀ (V : Type v) (_act : MulAction (Equiv.Perm R) V) (x : V),
    Countable (MulAction.orbit (Equiv.Perm R) x) →
    ∃ F : Finset R, (∀ σ : Equiv.Perm R, (∀ a ∈ F, σ a = a) → σ • x = x) ∧
      ∀ σ : Equiv.Perm R, σ • x = x → ∀ a ∈ F, σ a ∈ F

variable {V : Type v} [MulAction (rowGroup I) V]

/-- A finite subset of a small region which supports the point for all
permutations inside that region and is setwise preserved by its stabilizer. -/
def LocalCore (R : Set ℕ) (F : Finset ℕ) (x : V) : Prop :=
  (↑F : Set ℕ) ⊆ R ∧
    (∀ g : rowGroup I, moved g.val ⊆ R → (∀ a ∈ F, g.val a = a) → g • x = x) ∧
    ∀ g : rowGroup I, moved g.val ⊆ R → g • x = x → ∀ a ∈ F, g.val a ∈ F

theorem local_core (dnt : SmallIndexStatement.{v}) (x : V) (count : Countable (MulAction.orbit (rowGroup I) x))
    (R : Set ℕ) (inf : R.Infinite) (small : I.small R) : ∃ F, LocalCore (I := I) R F x := by
  classical
  let action := MulAction.compHom V (extendRow R small)
  let := action
  have incl : MulAction.orbit (Equiv.Perm R) x ⊆ MulAction.orbit (rowGroup I) x := by
    rintro _ ⟨g,rfl⟩
    exact ⟨extendRow R small g,rfl⟩
  have orbit : Countable (MulAction.orbit (Equiv.Perm R) x) :=
    (Set.inclusion_injective incl).countable
  obtain ⟨F,point,set'⟩ := dnt R inf V action x orbit
  let F' := F.map (Function.Embedding.subtype R)
  refine ⟨F',?_,?_,?_⟩
  · rintro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  · intro g loc fix
    obtain ⟨σ,rfl⟩ := local_lifts R small g loc
    apply point σ
    intro a ha
    exact Subtype.ext ((extendRow_mem R small σ a).symm.trans (fix a.val (Finset.mem_map_of_mem _ ha)))
  · intro g loc fixed a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨σ,rfl⟩ := local_lifts R small g loc
    change (extendRow R small σ).val b.val ∈ F'
    rw [extendRow_mem]
    exact Finset.mem_map_of_mem _ (set' σ fixed b hb)

end EDMRows
end

section
namespace EDMRows
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

/-- In the ground universe, an internal set with no uncountable internally
well-orderable subset has only countably many vertices fixed by any one support. -/
def NoLargeFixed (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V] (X : Set V) : Prop :=
  ∀ E : Support, Admissible I E → Countable {x : V // x ∈ X ∧ Supports I E x}

def SetSupported (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V] (E : Support) (X : Set V) : Prop :=
  ∀ (g : Group I), Fixes I g E → ∀ v ∈ X, g • v ∈ X

theorem Fixes.inverse {g : Group I} {E : Support} (h : Fixes I g E) : Fixes I g⁻¹ E := by
  intro n a ha
  change (g n).val.symm a = a
  exact (g n).val.injective (((g n).val.apply_symm_apply a).trans (h n a ha).symm)

theorem Supports.mono {S T : Support} {x : V} (h : Supports I S x) (sub : ∀ n, S n ⊆ T n) :
    Supports I T x := fun g fix => h g (fun n a ha => fix n a (sub n ha))

theorem Supports.transport {S T : Support} {x : V} (h : Supports I S x) (g : Group I)
    (maps : ∀ n a, a ∈ S n → (g n).val a ∈ T n) : Supports I T (g • x) := by
  intro k fix
  have conj : Fixes I (g⁻¹*k*g) S := by
    intro n a ha
    change (g n).val.symm ((k n).val ((g n).val a)) = a
    rw [fix _ _ (maps _ _ ha),(g n).val.symm_apply_apply]
  have eq := congrArg (fun y => g • y) (h _ conj)
  simpa only [mul_smul,smul_inv_smul] using eq

theorem admissible_join {E F : Support} (he : Admissible I E) (hf : Admissible I F) :
    Admissible I (fun n => E n ∪ F n) := by
  apply (he.union hf).subset
  intro n h
  by_contra out
  exact h (I.union (Classical.byContradiction (fun l => out (Or.inl l)))
    (Classical.byContradiction (fun r => out (Or.inr r))))

def whole (E : Support) (F : Finset ℕ) : Support := fun n => if n ∈ F then Set.univ else E n

theorem admissible_whole {E : Support} (h : Admissible I E) (F : Finset ℕ) : Admissible I (whole E F) := by
  apply (F.finite_toSet.union h).subset
  intro n hn
  by_cases mem : n ∈ F
  · exact Or.inl mem
  · change ¬I.small (whole E F n) at hn
    exact Or.inr (by simpa [whole,mem] using hn)

/-- Encode the membership pattern of a real on the first n bits. -/
noncomputable def prefixCode (r : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact Encodable.encode ((Finset.range n).filter (· ∈ r))

theorem codes_diverge {r s : Set ℕ} (ne : r ≠ s) : ∃ k, ∀ n > k, prefixCode r n ≠ prefixCode s n := by
  classical
  obtain ⟨k,diff⟩ : ∃ k, ¬ (k ∈ r ↔ k ∈ s) := by
    by_contra! same
    exact ne (Set.ext same)
  refine ⟨k,fun n gt eq => diff ?_⟩
  have hc := Encodable.encode_injective (α := Finset ℕ) eq
  simpa [Finset.mem_range,gt] using Finset.ext_iff.mp hc k

/-- Infinitely many disjoint copies of a small set inside one small reserve.
All permutations fix the prescribed base and are permissible row moves. -/
theorem movable_copies {S E : Set ℕ} (hs : I.small S) (he : I.small E) :
    ∃ (R : Set ℕ) (σ : ℕ → rowGroup I), I.small R ∧
      (∀ d a, a ∈ E → (σ d).val a = a) ∧
      (∀ d a, a ∈ S → (σ d).val a ∈ E ∪ R) ∧
      ∀ {d e}, d ≠ e → ∀ {a b}, a ∈ S → b ∈ S →
        (σ d).val a = (σ e).val b → (σ d).val a ∈ E := by
  classical
  let D := S \ E
  obtain ⟨R,avoid,inf,hr⟩ := I.fresh_reserve (I.union hs he)
  let := inf.to_subtype
  let embed := Infinite.natEmbedding R
  let f (d : ℕ) : D ↪ ℕ := ⟨fun a => (embed (Nat.pair d a.val)).val,
    fun a b eq => Subtype.ext (Nat.pair_eq_pair.mp (embed.injective (Subtype.ext eq))).2⟩
  have inR (d) (a : D) : f d a ∈ R := (embed _).property
  have dis (d) (a : D) : f d a ∉ D := fun hd => avoid (inR d a) (Or.inl hd.1)
  let g (d : ℕ) := exchange (f d) (dis d)
  have perm (d : ℕ) : g d ∈ rowGroup I := by
    apply I.down (T := S ∪ R) _ (I.union hs hr)
    intro a mov
    by_contra out
    exact mov (exchange_outside (f d) (fun h => out (Or.inl h.1))
      (fun ⟨b,eq⟩ => out (Or.inr (eq ▸ inR d b))))
  let σ (d : ℕ) : rowGroup I := ⟨g d,perm d⟩
  have old (d a) (ha : a ∈ E) : (σ d).val a = a := exchange_outside (f d)
    (fun h => h.2 ha) (fun ⟨b,eq⟩ => avoid (inR d b) (Or.inr (eq ▸ ha)))
  have move (d a) (ha : a ∈ S) (no : a ∉ E) :
      (σ d).val a = f d ⟨a,ha,no⟩ := exchange_left (f d) ⟨a,ha,no⟩
  refine ⟨R,σ,hr,old,?_,?_⟩
  · intro d a ha
    by_cases keep : a ∈ E
    · exact Or.inl ((old _ _ keep).symm ▸ keep)
    · exact Or.inr ((move _ _ ha keep).symm ▸ inR _ _)
  · intro d e de a b ha hb eq
    by_cases aa : a ∈ E
    · exact (old _ _ aa).symm ▸ aa
    by_cases bb : b ∈ E
    · exact (eq.trans (old _ _ bb)).symm ▸ bb
    rw [move _ _ ha aa,move _ _ hb bb] at eq
    exact (de (Nat.pair_eq_pair.mp (embed.injective (Subtype.ext eq))).1).elim

end EDMRows
end

section
open Set Function
namespace EDMIndex

noncomputable def enumerate (A : Type*) [Countable A] [Infinite A] : A ≃ ℕ :=
  @Denumerable.eqv _ (nonempty_denumerable A).some

private theorem send_set {A : Type*} [Countable A] {D T : Set A} (d : D.Infinite)
    (dc : Dᶜ.Infinite) (t : T.Infinite) (tc : Tᶜ.Infinite) :
    ∃ p : Equiv.Perm A, p '' D = T := by
  classical
  letI := d.to_subtype
  letI := t.to_subtype
  letI := dc.to_subtype
  letI := tc.to_subtype
  let e := (enumerate D).trans (enumerate T).symm
  let c := (enumerate ↥(Dᶜ : Set A)).trans (enumerate ↥(Tᶜ : Set A)).symm
  let p := (Equiv.Set.compl (s := D) (t := T) e).symm c
  refine ⟨p.val,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (p.property ⟨a,ha⟩).symm ▸ (e ⟨a,ha⟩).property
  · intro a ha
    let b := e.symm ⟨a,ha⟩
    exact ⟨b,b.property,(p.property b).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

def coord (i j n : ℕ) : Space := (i,j,0,n)
noncomputable def branch (s : Set ℕ) (n : ℕ) : Space := (n,0,0,EDMRows.prefixCode s n)
def spare (n : ℕ) : Space := (n,1,0,0)

theorem different_branches {s t : Set ℕ} (ne : s ≠ t) :
    (range (branch s) ∩ range (branch t)).Finite := by
  obtain ⟨k,diff⟩ := EDMRows.codes_diverge ne
  apply ((Finset.range (k+1)).finite_toSet.image (branch s)).subset
  rintro _ ⟨⟨m,rfl⟩,⟨n,eq⟩⟩
  have nm : n=m := congrArg Prod.fst eq
  subst n
  have same := congrArg (fun z : Space => z.2.2.2) eq
  have bound : ¬m>k := fun gt => diff m gt same.symm
  exact ⟨m,Finset.mem_range.mpr (by omega),rfl⟩

theorem spare_branches (s t : Set ℕ) :
    (range (branch s) ∪ range (branch t))ᶜ.Infinite := by
  apply (infinite_range_of_injective (f := spare) (fun a b h => congrArg Prod.fst h)).mono
  rintro _ ⟨n,rfl⟩ (⟨m,h⟩|⟨m,h⟩) <;> exact Nat.zero_ne_one (congrArg (fun z : Space => z.2.1) h)

private theorem start_support {V : Type*} [MulAction (Equiv.Perm Space) V] (x : V)
    (hc : Countable (MulAction.orbit (Equiv.Perm Space) x)) :
    ∃ D : Set Space, D.Infinite ∧ Dᶜ.Infinite ∧ Supported D x := by
  classical
  obtain ⟨i,j,fix⟩ := fixed_slice x hc
  let s := coord i j
  let S := range s
  let e : ℕ ≃ S := Equiv.ofInjective s (fun _ _ h => congrArg (fun z : Space => z.2.2.2) h)
  have inf := Set.infinite_range_of_injective (f := s) (fun _ _ h => congrArg (fun z : Space => z.2.2.2) h)
  have co : Sᶜ.Infinite := by
    apply (Set.infinite_range_of_injective (f := coord (i+1) j)
      (fun a b h => congrArg (fun z : Space => z.2.2.2) h)).mono
    rintro _ ⟨n,rfl⟩ ⟨m,h⟩
    have := congrArg Prod.fst h
    change i = i+1 at this
    omega
  refine ⟨Sᶜ,co,by simpa using inf,?_⟩
  intro p hp
  have sim (z : Space) : p z ∈ S ↔ z ∈ S := by
    constructor
    · intro h; by_contra no; exact no (hp z no ▸ h)
    · intro h; by_contra no; exact no ((p.injective (hp (p z) no)).symm ▸ h)
  let f := e.symm.permCongr (p.subtypePerm sim)
  have eq : p = slicePerm i j f := by
    apply Equiv.ext
    intro z
    rcases z with ⟨r,m,z,n⟩
    by_cases inside : r=i ∧ m=j ∧ z=0
    · rcases inside with ⟨rfl,rfl,rfl⟩
      have rel : (s (f n)) = p (s n) := by
        change ((e (e.symm ((p.subtypePerm sim) (e n)))).val) = _
        rw [e.apply_symm_apply]; rfl
      simpa [s,coord,slicePerm,along] using rel.symm
    · have no : (r,m,z,n) ∈ Sᶜ := by
        rintro ⟨u,h⟩; cases h; exact inside ⟨rfl,rfl,rfl⟩
      rw [hp _ no]
      simp [slicePerm,along,inside]
  simpa only [eq] using fix f

theorem space_finite_support {V : Type*} [MulAction (Equiv.Perm Space) V] (x : V)
    (hc : Countable (MulAction.orbit (Equiv.Perm Space) x)) :
    ∃ D : Finset Space, Supported (D : Set Space) x := by
  classical
  obtain ⟨E,inf,co,sup⟩ := start_support x hc
  have fan (s : Set ℕ) : ∃ p : Equiv.Perm Space, p '' E = range (branch s) :=
    send_set inf co (infinite_range_of_injective (fun a b h => congrArg Prod.fst h))
      (by simpa using spare_branches s s)
  choose p hp using fan
  let v (s : Set ℕ) : MulAction.orbit (Equiv.Perm Space) x := ⟨p s • x,_,rfl⟩
  letI := hc
  let embed := (nonempty_embedding_nat (MulAction.orbit (Equiv.Perm Space) x)).some
  have no : ¬Injective v := fun inj => Function.cantor_injective (embed ∘ v) (embed.injective.comp inj)
  obtain ⟨s,t,eq,ne⟩ := Function.not_injective_iff.mp no
  have same : p s • x = p t • x := congrArg Subtype.val eq
  have hs := transport sup (p s)
  have ht := transport sup (p t)
  rw [hp] at hs ht
  rw [← same] at ht
  have core := intersect hs ht (spare_branches s t)
  have back := transport core (p s)⁻¹
  rw [inv_smul_smul] at back
  have fin := (different_branches ne).image (fun z => ((p s)⁻¹ : Equiv.Perm Space) z)
  exact ⟨fin.toFinset,by simpa only [fin.coe_toFinset] using back⟩

theorem finite_support {A V : Type*} [Countable A] [Infinite A] [MulAction (Equiv.Perm A) V]
    (x : V) (hc : Countable (MulAction.orbit (Equiv.Perm A) x)) :
    ∃ D : Finset A, Supported (D : Set A) x := by
  classical
  let e := (enumerate Space).trans (enumerate A).symm
  let H := e.permCongrHom
  let act := MulAction.compHom V H.toMonoidHom
  letI := act
  have sub : MulAction.orbit (Equiv.Perm Space) x ⊆ MulAction.orbit (Equiv.Perm A) x := by
    rintro _ ⟨g,rfl⟩; exact ⟨H g,rfl⟩
  letI : Countable (MulAction.orbit (Equiv.Perm A) x) := hc
  obtain ⟨D,hd⟩ := space_finite_support x ((Set.inclusion_injective sub).countable)
  refine ⟨D.map e.toEmbedding,fun p hp => ?_⟩
  have hit := hd (H.symm p) (fun a ha => by
    apply e.injective
    change e (e.symm (p (e a))) = e a
    rw [e.apply_symm_apply]
    exact hp _ (Finset.mem_map_of_mem _ ha))
  change H (H.symm p) • x = x at hit
  simpa using hit

/-- Countable-index point stabilizers lie between pointwise and setwise
stabilizers of one finite set (the countable-index small-index theorem). -/
theorem countable_index.{v} : EDMRows.SmallIndexStatement.{v} := by
  classical
  intro R inf V act x count
  letI := inf.to_subtype
  obtain ⟨D,hd⟩ := finite_support x count
  let P (n : ℕ) := ∃ E : Finset R, Supported (E : Set R) x ∧ E.card=n
  have ex : ∃ n, P n := ⟨_,D,hd,rfl⟩
  obtain ⟨F,sf,sz⟩ := Nat.find_spec ex
  have least (T : Finset R) (st : Supported (T : Set R) x) : F ⊆ T := by
    have cut := intersect sf st (F.finite_toSet.union T.finite_toSet).infinite_compl
    have int : Supported ((F ∩ T : Finset R) : Set R) x := by simpa only [Finset.coe_inter] using cut
    have le : F.card ≤ (F ∩ T).card := sz ▸ Nat.find_min' ex (show P _ from ⟨_,int,rfl⟩)
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left le) ▸ Finset.inter_subset_right
  refine ⟨F,sf,fun g gx a ha => ?_⟩
  have tr := transport sf g⁻¹
  have inv : g⁻¹ • x = x := by simpa only [inv_smul_smul] using congrArg (fun y => g⁻¹ • y) gx.symm
  rw [inv] at tr
  have tr' : Supported ((F.map g.symm.toEmbedding : Finset R) : Set R) x := by simpa using tr
  obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp (least _ tr' ha)
  have eq' : g a = b := (congrArg g eq).symm.trans (g.apply_symm_apply b)
  exact eq'.symm ▸ hb

end EDMIndex
end

section
namespace EDMRows
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

/-- If no one support fixes an uncountable part of the vertex set pointwise,
then each vertex has a relative support consisting of finitely many whole
rows. Binary reals encode mutually disjoint copies in all sufficiently late
rows whenever the reals differ. -/
theorem finite_rows_support {X : Set V} {E S : Support} {x : V} (xe : x ∈ X)
    (stable : SetSupported I E X) (small : NoLargeFixed I X)
    (he : Admissible I E) (hs : Admissible I S) (sx : Supports I S x) :
    ∃ F : Finset ℕ, Supports I (whole E F) x := by
  classical
  let bad := (he.union hs).toFinset
  have good {n} (hn : n ∉ bad) : I.small (E n) ∧ I.small (S n) := by
    have h : n ∉ {j | ¬I.small (E j)} ∪ {j | ¬I.small (S j)} := by simpa [bad] using hn
    exact ⟨Classical.byContradiction (fun q => h (Or.inl q)),Classical.byContradiction (fun q => h (Or.inr q))⟩
  have choose_row (n : ℕ) : ∃ (R : Set ℕ) (σ : ℕ → rowGroup I), I.small R ∧
      (∀ d a, a ∈ E n → (σ d).val a = a) ∧ (n ∉ bad →
      (∀ d a, a ∈ S n → (σ d).val a ∈ E n ∪ R) ∧
      ∀ {d e}, d ≠ e → ∀ {a b}, a ∈ S n → b ∈ S n →
        (σ d).val a = (σ e).val b → (σ d).val a ∈ E n) := by
    by_cases hn : n ∈ bad
    · exact ⟨∅,fun _ => 1,I.finite Set.finite_empty,fun _ _ _ => rfl,fun h => (h hn).elim⟩
    obtain ⟨R,σ,hr,fix,placed,disj⟩ := movable_copies (good hn).2 (good hn).1
    exact ⟨R,σ,hr,fix,fun _ => ⟨placed,disj⟩⟩
  choose R σ hr fix place using choose_row
  let g (r : Set ℕ) (n : ℕ) := σ n (prefixCode r n)
  let B (r : Set ℕ) := whole (fun n => E n ∪ (g r n).val '' (S n)) bad
  let common := whole (fun n => E n ∪ R n) bad
  have admiss : Admissible I common := admissible_whole (admissible_join he ((Set.finite_empty).subset
    (fun n h => (h (hr n)).elim))) bad
  have ge (r) : Fixes I (g r) E := fun n => fix n _
  have sb (r) : Supports I (B r) (g r • x) := sx.transport _ (fun n a ha => by
    by_cases hn : n ∈ bad
    · simp [B,whole,hn]
    · simpa only [B,whole,ite_eq_right hn] using
        (show (g r n).val a ∈ E n ∪ (g r n).val '' (S n) from Or.inr ⟨a,ha,rfl⟩))
  have contained (r n) : B r n ⊆ common n := by
    by_cases hn : n ∈ bad
    · simp [B,common,whole,hn]
    · apply Set.Subset.trans (show B r n ⊆ E n ∪ (g r n).val '' S n by simp [B,whole,hn])
      simp only [common,whole,ite_eq_right hn]
      rintro a (h | ⟨b,h,rfl⟩)
      · exact Or.inl h
      · exact (place n hn).1 _ _ h
  let Y := {v : V // v ∈ X ∧ Supports I common v}
  let := small common admiss
  let y (r : Set ℕ) : Y := ⟨g r • x,stable (g r) (ge r) x xe,(sb r).mono (contained r)⟩
  obtain ⟨enc⟩ := nonempty_embedding_nat Y
  obtain ⟨r,s,eq,ne⟩ : ∃ r s : Set ℕ, y r = y s ∧ r ≠ s := by
    by_contra! injective
    exact Function.cantor_injective (fun r => enc (y r)) (enc.injective.comp (fun _ _ => injective _ _))
  obtain ⟨k,diff⟩ := codes_diverge ne
  let F := bad ∪ Finset.range (k+1)
  have section' (n) : B r n = B s n ∨ I.small (B r n) ∧ I.small (B s n) := by
    by_cases hn : n ∈ bad
    · exact Or.inl (by simp [B,whole,hn])
    · have thin : I.small (common n) := by simpa [common,whole,hn] using I.union (good hn).1 (hr n)
      exact Or.inr ⟨I.down (contained _ _) thin,I.down (contained _ _) thin⟩
  have yy : g r • x = g s • x := congrArg Subtype.val eq
  have sy : Supports I (B s) (g r • x) := yy.symm ▸ sb s
  have inter := supports_intersection _ _ _ section' (sb r) sy
  have restricted : Supports I (whole E F) (g r • x) := by
    apply inter.mono
    intro n a both
    by_cases hn : n ∈ F
    · simp [whole,hn]
    · have nb : n ∉ bad := fun h => hn (Finset.mem_union_left _ h)
      have late : k < n := Nat.lt_of_not_ge (fun h => hn (Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))
      simp only [whole,ite_eq_right hn]
      simp only [B,whole,ite_eq_right nb,Set.mem_inter_iff,Set.mem_union,Set.mem_image] at both
      rcases both with ⟨h | ⟨c,hc,hca⟩, h' | ⟨d,hd,hda⟩⟩
      · exact h
      · exact h
      · exact h'
      · exact hca ▸ (place n nb).2 (diff n late) hc hd (hca.trans hda.symm)
  refine ⟨F, ?_⟩
  have back := restricted.transport (T := whole E F) (g r)⁻¹ (fun n a ha => by
    by_cases hn : n ∈ F
    · simp [whole,hn]
    · have h : a ∈ E n := by simpa [whole,hn] using ha
      simpa only [whole,ite_eq_right hn,(ge r).inverse n a h] using h)
  simpa using back

end EDMRows
end

section
namespace EDMRows
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (rowGroup I) V]

private theorem swap_local {R : Set ℕ} {a b : ℕ} (ha : a ∈ R) (hb : b ∈ R) :
    moved (Equiv.swap a b) ⊆ R := by
  intro c mov
  by_contra out
  exact mov (Equiv.swap_apply_of_ne_of_ne (fun e => out (e ▸ ha)) (fun e => out (e ▸ hb)))

private theorem incompatible {R T : Set ℕ} {F G : Finset ℕ} {x : V}
    (left : LocalCore (I := I) R F x) (right : LocalCore (I := I) T G x) (inf : (R ∩ T).Infinite)
    {a : ℕ} (ar : a ∈ R) (at' : a ∈ T) (af : a ∈ F) (ag : a ∉ G) : False := by
  classical
  obtain ⟨b,hb,out⟩ := (inf.sdiff (F ∪ G).finite_toSet).nonempty
  have bf : b ∉ F := fun h => out (Finset.mem_union_left _ h)
  have bg : b ∉ G := fun h => out (Finset.mem_union_right _ h)
  let σ : rowGroup I := ⟨Equiv.swap a b,small_swap I a b⟩
  have fix := right.2.1 σ (swap_local at' hb.2) (fun c hc =>
    Equiv.swap_apply_of_ne_of_ne (fun e => ag (e ▸ hc)) (fun e => bg (e ▸ hc)))
  have after := left.2.2 σ (swap_local ar hb.1) fix a af
  exact bf (by simpa [σ] using after)

private theorem compatible {R T : Set ℕ} {F G : Finset ℕ} {x : V}
    (left : LocalCore (I := I) R F x) (right : LocalCore (I := I) T G x) (inf : R.Infinite)
    (sub : R ⊆ T) {a : ℕ} (ar : a ∈ R) : a ∈ F ↔ a ∈ G := by
  have both : (R ∩ T).Infinite := inf.mono (fun _ h => ⟨h,sub h⟩)
  exact ⟨fun h => Classical.byContradiction (incompatible left right both ar (sub ar) h),
    fun h => Classical.byContradiction (incompatible right left (by simpa [Set.inter_comm] using both) (sub ar) ar h)⟩

/-- The paper's countable-orbit row lemma. The sole group-theoretic input is
the independently named small-index theorem for the full symmetric group.
No continuity condition is imposed on the row-group action. -/
theorem countable_orbit_finite_support (dnt : SmallIndexStatement.{v}) (x : V)
    (countable : Countable (MulAction.orbit (rowGroup I) x)) :
    ∃ F : Finset ℕ, ∀ g : rowGroup I, (∀ a ∈ F, g.val a = a) → g • x = x := by
  classical
  let U := {R : Set ℕ // R.Infinite ∧ I.small R}
  have cores (R : U) := local_core (I := I) dnt x countable R.val R.property.1 R.property.2
  choose f good using cores
  let F : Set ℕ := {a | ∃ R : U, a ∈ f R}
  have cut (R : U) {a : ℕ} (ha : a ∈ R.val) (inF : a ∈ F) : a ∈ f R := by
    obtain ⟨T,ht⟩ := inF
    let W : U := ⟨R.val ∪ T.val,R.property.1.mono Set.subset_union_left,I.union R.property.2 T.property.2⟩
    have atT := (good T).1 ht
    have up := (compatible (good T) (good W) T.property.1 Set.subset_union_right atT).mp ht
    exact (compatible (good R) (good W) R.property.1 Set.subset_union_left ha).mpr up
  have finite : F.Finite := by
    by_contra infinite
    obtain ⟨R,sub,inf,small⟩ := I.tall infinite
    let j : U := ⟨R,inf,small⟩
    exact inf ((f j).finite_toSet.subset (fun a ha => cut j ha (sub ha)))
  refine ⟨finite.toFinset,fun g fix => ?_⟩
  obtain ⟨T,_,inf,small⟩ := I.fresh_reserve (I.finite Set.finite_empty)
  let R : U := ⟨T ∪ moved g.val,inf.mono Set.subset_union_left,I.union small g.property⟩
  exact (good R).2.1 g Set.subset_union_right (fun a ha => fix a (finite.mem_toFinset.mpr ⟨R,ha⟩))

end EDMRows
end

section
namespace EDMRows
variable (I : TallIdeal ℕ)

/-- Pull the row ideal back to an enumeration of any positive residual row. -/
def TallIdeal.pull (e : ℕ ↪ ℕ) (positive : ¬I.small (Set.range e)) : TallIdeal ℕ where
  small S := I.small (e '' S)
  down h := I.down (Set.image_mono h)
  union {S T} hs ht := by simpa [Set.image_union] using I.union hs ht
  finite f := I.finite (f.image e)
  proper h := positive (by simpa using h)
  tall {S} hs := by
    obtain ⟨R,sub,inf,hr⟩ := I.tall (hs.image e.injective.injOn)
    have incl : e ⁻¹' R ⊆ S := by
      intro a ha
      obtain ⟨b,hb,eq⟩ := sub ha
      exact e.injective eq ▸ hb
    have ran := sub.trans (Set.image_subset_range _ _)
    exact ⟨e ⁻¹' R,incl,inf.preimage ran, I.down (Set.image_preimage_subset ..) hr⟩

variable {I}
noncomputable def liftPerm (e : ℕ ↪ ℕ) (positive : ¬I.small (Set.range e)) :
    rowGroup (I.pull e positive) →* rowGroup I := by
  let f := (Equiv.Perm.viaEmbeddingHom e).comp (rowGroup (I.pull e positive)).subtype
  apply f.codRestrict (rowGroup I)
  intro g
  apply I.down (T := e '' moved g.val) _ g.property
  intro a mov
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b,rfl⟩ := ha
    exact ⟨b,fun eq => mov ((g.val.viaEmbedding_apply e b).trans (congrArg e eq)),rfl⟩
  · exact (mov (g.val.viaEmbedding_apply_of_notMem e a ha)).elim

theorem lift_inside (e : ℕ ↪ ℕ) (pos : ¬I.small (Set.range e)) (σ : rowGroup (I.pull e pos)) (a : ℕ) :
    (liftPerm e pos σ).val (e a) = e (σ.val a) := σ.val.viaEmbedding_apply e a

theorem lift_outside (e : ℕ ↪ ℕ) (pos : ¬I.small (Set.range e)) (σ : rowGroup (I.pull e pos))
    {a : ℕ} (ha : a ∉ Set.range e) : (liftPerm e pos σ).val a = a := σ.val.viaEmbedding_apply_of_notMem e a ha

theorem lift_surjects (e : ℕ ↪ ℕ) (pos : ¬I.small (Set.range e)) (g : rowGroup I)
    (loc : moved g.val ⊆ Set.range e) : ∃ σ, liftPerm e pos σ = g := by
  classical
  let book := Equiv.ofInjective e e.injective
  let q := g.val.subtypePerm (stays g loc)
  let p := book.trans (q.trans book.symm)
  have eq (b : ℕ) : e (p b) = g.val (e b) := congrArg Subtype.val (book.apply_symm_apply (q (book b)))
  have valid : p ∈ rowGroup (I.pull e pos) := by
    apply I.down (T := moved g.val) _ g.property
    rintro _ ⟨a,move,rfl⟩ equal
    exact move (e.injective ((eq a).trans equal))
  let σ : rowGroup (I.pull e pos) := ⟨p,valid⟩
  refine ⟨σ,Subtype.ext (Equiv.ext (fun a => ?_))⟩
  by_cases inside : a ∈ Set.range e
  · obtain ⟨b,rfl⟩ := inside
    exact (lift_inside e pos σ b).trans (eq b)
  · exact (lift_outside e pos σ inside).trans (unchanged _ loc inside).symm

/-- Every co-small residual row has an external enumeration. -/
theorem row_enumeration {S : Set ℕ} (small : I.small S) :
    ∃ e : ℕ ↪ ℕ, Set.range e = Sᶜ ∧ ¬I.small (Set.range e) := by
  classical
  let := (I.infinite_complement small).to_subtype
  obtain ⟨d⟩ := nonempty_denumerable (Sᶜ : Set ℕ)
  let := d
  let iso := (Denumerable.eqv (Sᶜ : Set ℕ)).symm
  let e := iso.toEmbedding.trans (Function.Embedding.subtype (Sᶜ : Set ℕ))
  have ran : Set.range e = Sᶜ := by
    ext a
    constructor
    · rintro ⟨b,hb⟩
      exact hb ▸ (iso b).property
    · intro h
      exact ⟨iso.symm ⟨a,h⟩,congrArg Subtype.val (iso.apply_symm_apply _)⟩
  exact ⟨e,ran, fun h => I.proper (by simpa [ran] using I.union small h)⟩

end EDMRows
end

section
namespace EDMRows
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

def singleRow (I : TallIdeal ℕ) (n : ℕ) : rowGroup I →* Group I where
  toFun g := fun m => if m = n then g else 1
  map_one' := by funext m; split <;> rfl
  map_mul' g h := by funext m; by_cases eq : m = n <;> simp [eq]

theorem single_same (n : ℕ) (g : rowGroup I) : singleRow I n g n = g := ite_eq_left rfl
theorem single_other {n m : ℕ} (g : rowGroup I) (ne : m ≠ n) : singleRow I n g m = 1 := ite_eq_right ne

def Normalized (I : TallIdeal ℕ) (E : Support) : Prop := ∀ n, I.small (E n) ∨ E n = Set.univ

theorem supported_row_reduction (dnt : SmallIndexStatement.{v}) {E : Support} {X : Set V} {x : V}
    (ad : Admissible I E) (stable : SetSupported I E X) (small : NoLargeFixed I X) (hx : x ∈ X)
    (F : Finset ℕ) (supp : Supports I (whole E F) x) (norm : Normalized I E) (n : ℕ) :
    ∃ D : Finset ℕ, ∀ g : rowGroup I, (∀ a ∈ E n, g.val a = a) → (∀ a ∈ D, g.val a = a) →
      singleRow I n g • x = x := by
  classical
  rcases norm n with hn | full
  · obtain ⟨e,ran,large⟩ := row_enumeration (I := I) hn
    let J := I.pull e large
    let assign : rowGroup J →* Group I := (singleRow I n).comp (liftPerm e large)
    let action := MulAction.compHom V assign
    let := action
    have fixes (g : rowGroup J) : Fixes I (assign g) E := by
      intro m a ha
      by_cases eq : m = n
      · subst m
        change (singleRow I n (liftPerm e large g) n).val a = a
        rw [single_same]
        exact lift_outside e large g (by simpa only [ran,Set.mem_compl_iff,not_not] using ha)
      · change (singleRow I n (liftPerm e large g) m).val a = a
        rw [single_other _ eq]
        rfl
    have preserves (g : rowGroup J) : ∀ m a, a ∈ whole E F m → (assign g m).val a ∈ whole E F m := by
      intro m a ha
      by_cases h : m ∈ F
      · simp [whole,h]
      · have aa : a ∈ E m := by simpa [whole,h] using ha
        exact (fixes g m a aa).symm ▸ ha
    have incl : MulAction.orbit (rowGroup J) x ⊆ {z | z ∈ X ∧ Supports I (whole E F) z} := by
      rintro _ ⟨g,rfl⟩
      exact ⟨stable (assign g) (fixes g) _ hx,supp.transport (assign g) (preserves g)⟩
    let : Countable ↥({z : V | z ∈ X ∧ Supports I (whole E F) z} : Set V) :=
      small (whole E F) (admissible_whole ad F)
    have orb : Countable (MulAction.orbit (rowGroup J) x) := (Set.inclusion_injective incl).countable
    obtain ⟨K,hK⟩ := countable_orbit_finite_support (I := J) dnt x orb
    refine ⟨K.map e,fun g old fin => ?_⟩
    have loc : moved g.val ⊆ Set.range e := by
      rw [ran]
      exact fun a moved' ha => moved' (old a ha)
    obtain ⟨σ,rfl⟩ := lift_surjects e large g loc
    apply hK σ
    intro a ha
    exact e.injective ((lift_inside e large σ a).symm.trans (fin _ (Finset.mem_map_of_mem e ha)))
  · refine ⟨∅,fun g old _ => ?_⟩
    have eq : g = 1 := Subtype.ext (Equiv.ext (fun a => old a (full ▸ Set.mem_univ a)))
    simp [eq]

/-- Split off all the finitely many whole rows. For each of those rows its
allowed action is controlled by a finite set of points, and the remaining
factor fixes the existing row support. -/
theorem split_rows {E : Support} {x : V} (F : Finset ℕ) (sx : Supports I (whole E F) x)
    (g : Group I) (fix : Fixes I g E) (rows : ∀ n ∈ F, singleRow I n (g n) • x = x) : g • x = x := by
  classical
  let keep (K : Finset ℕ) (i : ℕ) := if i ∈ K then g i else 1
  have finite (K : Finset ℕ) (sub : K ⊆ F) : keep K • x = x := by
    induction K using Finset.induction_on with
    | empty =>
      have eq : keep ∅ = 1 := by funext i; simp [keep]
      rw [eq,one_smul]
    | insert n s hn ih =>
      have eq : keep (insert n s) = singleRow I n (g n) * keep s := by
        funext i
        by_cases e : i = n
        · subst i
          change (if n ∈ insert n s then g n else 1) = singleRow I n (g n) n * _
          simp [single_same, keep,hn]
        · change (if i ∈ insert n s then g i else 1) = singleRow I n (g n) i * _
          simp [single_other _ e,keep,e]
      rw [eq,mul_smul,ih (Finset.insert_subset_iff.mp sub).2,rows _ (Finset.insert_subset_iff.mp sub).1]
  let rest (n : ℕ) := if n ∈ F then (1 : rowGroup I) else g n
  have stays : Fixes I rest (whole E F) := by
    intro i a ha
    by_cases h : i ∈ F
    · simp [rest,h]
    · simpa [rest,h] using fix i a (by simpa [whole,h] using ha)
  have eq : g = keep F * rest := by
    funext i
    change g i = keep F i * rest i
    by_cases h : i ∈ F <;> simp [keep,rest,h]
  rw [eq,mul_smul,sx _ stays,finite F (Finset.Subset.refl F)]

end EDMRows
end

section
namespace EDMRows
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

def addPoints (E : Support) (D : Finset Atom) : Support := fun n => E n ∪ {a | (n,a) ∈ D}

theorem finite_section (D : Finset Atom) (n : ℕ) : {a | (n,a) ∈ D}.Finite :=
  (D.image Prod.snd).finite_toSet.subset (fun _ ha => Finset.mem_image_of_mem _ ha)

theorem admissible_addPoints {E : Support} (h : Admissible I E) (D : Finset Atom) :
    Admissible I (addPoints E D) := by
  apply admissible_join h
  exact Set.finite_empty.subset (fun n bad => (bad (I.finite (finite_section D n))).elim)

def LeastSupport (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V] (E : Support) (x : V)
    (D : Finset Atom) : Prop := Supports I (addPoints E D) x ∧
      ∀ T : Finset Atom, Supports I (addPoints E T) x → D ⊆ T

theorem finite_points_support (dnt : SmallIndexStatement.{v}) {E S : Support} {X : Set V} {x : V}
    (xe : x ∈ X) (stable : SetSupported I E X) (small : NoLargeFixed I X)
    (he : Admissible I E) (hs : Admissible I S) (sx : Supports I S x) (norm : Normalized I E) :
    ∃ D : Finset Atom, Supports I (addPoints E D) x := by
  classical
  obtain ⟨F,wholeRows⟩ := finite_rows_support xe stable small he hs sx
  choose K control using supported_row_reduction dnt he stable small xe F wholeRows norm
  let D := F.biUnion (fun n => (K n).image (Prod.mk n))
  refine ⟨D,fun g fix => split_rows F wholeRows g (fun n a ha => fix n a (Or.inl ha)) ?_⟩
  intro n hn
  exact control n (g n) (fun a ha => fix n a (Or.inl ha)) (fun a ha => fix n a (Or.inr
    (Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image_of_mem _ ha⟩)))

theorem relative_intersection {E : Support} {x : V} (norm : Normalized I E)
    (D T : Finset Atom) (hd : Supports I (addPoints E D) x) (ht : Supports I (addPoints E T) x) :
    Supports I (addPoints E (D ∩ T)) x := by
  classical
  have types (n) : addPoints E D n = addPoints E T n ∨ I.small (addPoints E D n) ∧ I.small (addPoints E T n) := by
    rcases norm n with h | h
    · exact Or.inr ⟨I.union h (I.finite (finite_section D n)),I.union h (I.finite (finite_section T n))⟩
    · exact Or.inl (by simp [addPoints,h])
  apply (supports_intersection _ _ _ types hd ht).mono
  rintro n a ⟨h | d, h' | t⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inl h'
  · exact Or.inr (Finset.mem_inter.mpr ⟨d,t⟩)

/-- A supported vertex in a supported set without any uncountable
pointwise-supported subset has a least finite relative point support. -/
theorem least_finite_support (dnt : SmallIndexStatement.{v}) {E S : Support} {X : Set V} {x : V}
    (xe : x ∈ X) (stable : SetSupported I E X) (small : NoLargeFixed I X)
    (he : Admissible I E) (hs : Admissible I S) (sx : Supports I S x) (norm : Normalized I E) :
    ∃! D : Finset Atom, LeastSupport I E x D := by
  classical
  obtain ⟨D,hd⟩ := finite_points_support dnt xe stable small he hs sx norm
  let p (n : ℕ) := ∃ K : Finset Atom, Supports I (addPoints E K) x ∧ K.card = n
  have pp : ∃ n, p n := ⟨D.card,D,hd,rfl⟩
  obtain ⟨K,hk,card⟩ := Nat.find_spec pp
  have least : LeastSupport I E x K := by
    refine ⟨hk,fun T ht => ?_⟩
    have inter := relative_intersection norm K T hk ht
    have size : K.card ≤ (K ∩ T).card := card ▸ Nat.find_min' pp (show p _ from ⟨_,inter,rfl⟩)
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left size) ▸ Finset.inter_subset_right
  exact ⟨K,least,fun T ht => Finset.Subset.antisymm (ht.2 K hk) (least.2 T ht.1)⟩

end EDMRows
end

section
namespace EDMRows
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

def atomEquiv (g : Group I) : Atom ≃ Atom where
  toFun a := g • a
  invFun a := g⁻¹ • a
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g

def imagePoints (g : Group I) (D : Finset Atom) : Finset Atom := D.map (atomEquiv g).toEmbedding

theorem mem_imagePoints (g : Group I) (D : Finset Atom) (a : Atom) :
    g • a ∈ imagePoints g D ↔ a ∈ D := Finset.mem_map' (atomEquiv g).toEmbedding

theorem points_transport {E : Support} {x : V} {D : Finset Atom} (h : Supports I (addPoints E D) x)
    (g : Group I) (fix : Fixes I g E) : Supports I (addPoints E (imagePoints g D)) (g • x) := by
  apply h.transport
  rintro n a (old | point)
  · exact Or.inl ((fix _ _ old).symm ▸ old)
  · exact Or.inr ((mem_imagePoints g D (n,a)).mpr point)

theorem LeastSupport.transport {E : Support} {x : V} {D : Finset Atom} (h : LeastSupport I E x D)
    (g : Group I) (fix : Fixes I g E) : LeastSupport I E (g • x) (imagePoints g D) := by
  refine ⟨points_transport h.1 g fix, fun T ht a ha => ?_⟩
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
  have back : Supports I (addPoints E (imagePoints g⁻¹ T)) x := by
    simpa only [inv_smul_smul] using points_transport ht g⁻¹ fix.inverse
  have mem := h.2 _ back hb
  obtain ⟨c,hc,eq⟩ := Finset.mem_map.mp mem
  change g⁻¹ • c = b at eq
  change g • b ∈ T
  rw [← eq,smul_inv_smul]
  exact hc

theorem LeastSupport.disjoint_base {E : Support} {x : V} {D : Finset Atom} (h : LeastSupport I E x D)
    {p : Atom} (hp : p ∈ D) : p.2 ∉ E p.1 := by
  intro old
  have er : Supports I (addPoints E (D.erase p)) x := by
    apply h.1.mono
    rintro n a (base | pt)
    · exact Or.inl base
    · by_cases eq : (n,a) = p
      · exact Or.inl (congrArg (fun z : Atom => z.2 ∈ E z.1) eq ▸ old)
      · exact Or.inr (Finset.mem_erase.mpr ⟨eq,pt⟩)
  exact Finset.notMem_erase _ _ (h.2 _ er hp)

/-- A supported injection to a ground natural-number sort is equivalently a
ground countability witness together with a common support fixing each vertex. -/
def InternallyCountable (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V] (X : Set V) : Prop :=
  Countable X ∧ ∃ E : Support, Admissible I E ∧ ∀ x ∈ X, Supports I E x

theorem countable_iff_supported_embedding {X : Set V} :
    InternallyCountable I X ↔ ∃ (f : X ↪ ℕ) (E : Support), Admissible I E ∧
      ∀ (g : Group I), Fixes I g E → ∀ x : X, ∃ y : X, y.val = g • x.val ∧ f y = f x := by
  constructor
  · rintro ⟨count,E,ad,fix⟩
    obtain ⟨f⟩ := nonempty_embedding_nat X
    exact ⟨f,E,ad,fun g hg x => ⟨x,(fix x.val x.property g hg).symm,rfl⟩⟩
  · rintro ⟨f,E,ad,stable⟩
    refine ⟨f.countable,E,ad,fun x hx g hg => ?_⟩
    obtain ⟨y,hy,he⟩ := stable g hg ⟨x,hx⟩
    exact hy.symm.trans (congrArg Subtype.val (f.injective he))

theorem countable_of_fixed {X : Set V} (small : NoLargeFixed I X) (E : Support) (ad : Admissible I E)
    (fixed : ∀ x ∈ X, Supports I E x) : InternallyCountable I X := by
  let := small E ad
  let f (x : X) : {v : V // v ∈ X ∧ Supports I E v} := ⟨x.val,x.property,fixed _ x.property⟩
  have inj : Function.Injective f := fun a b eq => Subtype.ext (congrArg (fun v : {z : V // z ∈ X ∧ Supports I E z} => v.val) eq)
  exact ⟨inj.countable,E,ad,fixed⟩

end EDMRows
end

section
namespace EDMRows
variable {I : TallIdeal ℕ}

/-- Infinite small reserves in each nonexceptional row; full rows need none. -/
structure Reserves (I : TallIdeal ℕ) (E : Support) (R : Support) : Prop where
  small : ∀ n, I.small (R n)
  away : ∀ n, R n ⊆ (E n)ᶜ
  infinite : ∀ n, E n ≠ Set.univ → (R n).Infinite

theorem exists_reserves {E : Support} (norm : Normalized I E) : ∃ R, Reserves I E R := by
  classical
  have pick (n) : ∃ R : Set ℕ, I.small R ∧ R ⊆ (E n)ᶜ ∧ (E n ≠ Set.univ → R.Infinite) := by
    rcases norm n with small | full
    · obtain ⟨R,sub,inf,hr⟩ := I.fresh_reserve small
      exact ⟨R,hr,sub,fun _ => inf⟩
    · exact ⟨∅,I.finite Set.finite_empty,Set.empty_subset _,fun h => (h full).elim⟩
  choose R hr hs hi using pick
  exact ⟨R,hr,hs,hi⟩

private theorem place_section {S E R : Set ℕ} (hs : S.Finite) (hr : I.small R)
    (away : R ⊆ Eᶜ) (disj : S ⊆ Eᶜ) (inf : R.Infinite) :
    ∃ g : rowGroup I, (∀ a ∈ E, g.val a = a) ∧ ∀ a ∈ S, g.val a ∈ R := by
  classical
  let U := R \ S
  let := (inf.sdiff hs).to_subtype
  let dest := Infinite.natEmbedding U
  let e : S ↪ ℕ := ⟨fun a => (dest a.val).val,fun a b h => Subtype.ext (dest.injective (Subtype.ext h))⟩
  have mem (a : S) : e a ∈ U := (dest a.val).property
  let σ := exchange e (fun a => (mem a).2)
  have ok : σ ∈ rowGroup I := by
    apply I.down (T := S ∪ R) _ (I.union (I.finite hs) hr)
    intro a move
    by_contra h
    exact move (exchange_outside e (fun hs => h (Or.inl hs))
      (fun ⟨b,eq⟩ => h (Or.inr (eq ▸ (mem b).1))))
  refine ⟨⟨σ,ok⟩,fun a ha => exchange_outside _ (fun z => disj z ha)
    (fun ⟨b,eq⟩ => away (mem b).1 (eq ▸ ha)),fun a ha => ?_⟩
  exact (show σ a = e ⟨a,ha⟩ from exchange_left _ ⟨a,ha⟩).symm ▸ (mem ⟨a,ha⟩).1

theorem Reserves.place {E R : Support} (reserve : Reserves I E R) (D : Finset Atom)
    (away : ∀ a ∈ D, a.2 ∉ E a.1) :
    ∃ g : Group I, Fixes I g E ∧ ∀ a ∈ D, (g a.1).val a.2 ∈ R a.1 := by
  classical
  have rowplace (n : ℕ) : ∃ g : rowGroup I, (∀ a ∈ E n, g.val a = a) ∧ ∀ a, (n,a) ∈ D → g.val a ∈ R n := by
    by_cases full : E n = Set.univ
    · exact ⟨1,fun _ _ => rfl,fun a h => (away (n,a) h (full ▸ Set.mem_univ a)).elim⟩
    · exact place_section (finite_section D n) (reserve.small n) (reserve.away n)
        (fun a ha => away (n,a) ha) (reserve.infinite n full)
  choose g fixes put using rowplace
  exact ⟨g,fixes,fun a ha => put a.1 a.2 ha⟩

variable {V : Type v} [MulAction (Group I) V]

/-- In the stabilizer of E∪R, exactly one point of the transported least
support can move, in its specified row. -/
theorem mark_one {E R : Support} (norm : Normalized I E) (reserve : Reserves I E R)
    {X : Set V} (stable : SetSupported I E X) {x : V} (hx : x ∈ X) {D : Finset Atom}
    (least : LeastSupport I E x D) (p : Atom) (hp : p ∈ D) :
    ∃ (y : V) (a : ℕ), y ∈ X ∧ a ∉ E p.1 ∪ R p.1 ∧ I.small (E p.1 ∪ R p.1) ∧
      ∀ (g : Group I), Fixes I g (fun n => E n ∪ R n) → (g • y = y ↔ (g p.1).val a = a) := by
  classical
  obtain ⟨k,ke,put⟩ := reserve.place D (fun _ ha => least.disjoint_base ha)
  let q := k • p
  have hq : q ∈ imagePoints k D := (mem_imagePoints _ _ _).mpr hp
  have qr : q.2 ∈ R p.1 := put p hp
  have thin : I.small (E p.1 ∪ R p.1) := by
    rcases norm p.1 with good | full
    · exact I.union good (reserve.small _)
    · exact (least.disjoint_base hp (full ▸ Set.mem_univ _)).elim
  obtain ⟨a,ha⟩ := (I.infinite_complement thin).nonempty
  let sw := swapAt I p.1 q.2 a
  have fixbase : Fixes I sw E := swapAt_fixes I E (reserve.away _ qr) (fun h => ha (Or.inl h))
  let y := sw • (k • x)
  let t := (p.1,a)
  let L := imagePoints sw (imagePoints k D)
  have core : LeastSupport I E y L := (least.transport k ke).transport sw fixbase
  have yt : y ∈ X := stable sw fixbase _ (stable k ke x hx)
  have hit : sw • q = t := by
    change (p.1,(swapAt I p.1 q.2 a p.1).val q.2) = (p.1,a)
    simp [swapAt]
  have inside : t ∈ L := hit ▸ (mem_imagePoints sw _ q).mpr hq
  have unique {b : Atom} (hb : b ∈ L) : b = t ∨ b.2 ∈ R b.1 := by
    obtain ⟨z,hz,eq⟩ := Finset.mem_map.mp hb
    change sw • z = b at eq
    subst b
    obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hz
    change k • u = z at eq
    have zr : z.2 ∈ R z.1 := eq ▸ put u hu
    by_cases roweq : z.1 = p.1
    · by_cases valEq : z.2 = q.2
      · have zz : z = q := Prod.ext roweq valEq
        exact Or.inl (zz ▸ hit)
      · have diff : z.2 ≠ a := fun e => ha (Or.inr (e ▸ (roweq ▸ zr)))
        have eqz : sw • z = z := by
          refine Prod.ext (show (sw • z).1 = z.1 from rfl) ?_
          change (if z.1 = p.1 then (⟨Equiv.swap q.2 a,small_swap I _ _⟩ : rowGroup I) else 1).val z.2 = z.2
          rw [ite_eq_left roweq]
          exact Equiv.swap_apply_of_ne_of_ne valEq diff
        exact Or.inr (eqz.symm ▸ zr)
    · have eqz : sw • z = z := by
        refine Prod.ext (show (sw • z).1 = z.1 from rfl) ?_
        change (swapAt I p.1 q.2 a z.1).val z.2 = z.2
        simp [swapAt,roweq]
      exact Or.inr (eqz.symm ▸ zr)
  refine ⟨y,a,yt,ha,thin,fun g fix => ?_⟩
  have fixedE : Fixes I g E := fun n b hb => fix n b (Or.inl hb)
  constructor
  · intro gy
    have moved := core.transport g fixedE
    rw [gy] at moved
    have sub' := moved.2 _ core.1
    have gt := (mem_imagePoints g L t).mpr inside
    rcases unique (sub' gt) with eq | present
    · exact congrArg Prod.snd eq
    · change (g p.1).val a ∈ R p.1 at present
      have same := (g p.1).val.injective (fix _ _ (Or.inr present))
      exact (ha (Or.inr (same ▸ present))).elim
  · intro ga
    apply core.1
    rintro n b (old | h)
    · exact fixedE _ _ old
    · rcases unique (b := (n,b)) h with eq | pres
      · exact congrArg (fun z : Atom => (g z.1).val z.2 = z.2) eq ▸ ga
      · exact fix _ _ (Or.inr pres)

end EDMRows
end

section
namespace ChoiceOmegaOne

open Set Cardinal Ordinal Order Filter

/-- Indices are the actual ground-model first uncountable ordinal. -/
abbrev Row := (ω₁ : Ordinal.{0}).ToType

theorem row_cof : Order.cof Row = ℵ₁ := (Ordinal.cof_toType _).trans Cardinal.cof_omega_one

theorem cofinal_uncountable {J : Set Row} (h : IsCofinal J) : ¬ J.Countable := by
  intro c
  have le := (Order.cof_le h).trans (Cardinal.le_aleph0_iff_set_countable.mpr c)
  exact Cardinal.aleph0_lt_aleph_one.not_ge (row_cof ▸ le)

theorem row_embedding {Y : Type w} (h : ¬ Countable Y) : Nonempty (Row ↪ Y) := by
  apply Cardinal.lift_mk_le.{0}.mp
  have large : ℵ₁ ≤ #Y := Cardinal.aleph_one_le_iff.mpr (lt_of_not_ge (fun e => h (Cardinal.mk_le_aleph0_iff.mp e)))
  simpa [Row] using large

end ChoiceOmegaOne
end

section
namespace ChoiceOmegaOne

open Set Cardinal Ordinal Order

private theorem countable_predecessors (i : Row) : Countable (Iio i) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt i (show (#Row).ord = typeLT Row by simp [Row])
  simpa [Row] using h

/-- The well-ordered Erdős-Dushnik-Miller partition theorem on the first
uncountable ordinal. An uncountable set with countable blue neighborhoods
yields an ω₁-long red clique by recursion. In the other case a nested
sequence of uncountable blue neighborhoods yields a countable blue clique. -/
theorem edm_on_rows (G : SimpleGraph Row) :
    (∃ e : ℕ ↪ Row, ∀ i j, i ≠ j → ¬ G.Adj (e i) (e j)) ∨
    (∃ e : Row ↪ Row, ∀ i j, i ≠ j → G.Adj (e i) (e j)) := by
  classical
  let blue (a b : Row) := a ≠ b ∧ ¬ G.Adj a b
  by_cases thin : ∃ Y : Set Row, ¬Y.Countable ∧ ∀ a ∈ Y, {b ∈ Y | blue a b}.Countable
  · obtain ⟨Y,big,allowed⟩ := thin
    have fresh (i : Row) (prev : ∀ j : Row, j < i → Y) :
        ∃ z : Y, ∀ j (h : j < i), (prev j h).val ≠ z.val ∧ G.Adj (prev j h).val z.val := by
      let _ := countable_predecessors i
      let bad (j : Iio i) : Set Row := {b ∈ Y | blue (prev j j.property).val b} ∪ {(prev j j.property).val}
      have count (j : Iio i) : (bad j).Countable :=
        (allowed _ (prev j j.property).property).union (countable_singleton _)
      have outside : ∃ z ∈ Y, z ∉ ⋃ j,bad j := by
        by_contra! all
        exact big ((Set.countable_iUnion count).mono all)
      obtain ⟨z,hz,good⟩ := outside
      refine ⟨⟨z,hz⟩,fun j hj => ?_⟩
      have no : z ∉ bad ⟨j,hj⟩ := fun h => good (mem_iUnion.2 ⟨⟨j,hj⟩,h⟩)
      have ne : (prev j hj).val ≠ z := fun e => no (Or.inr e.symm)
      exact ⟨ne,by by_contra miss; exact no (Or.inl ⟨hz,ne,miss⟩)⟩
    choose step ok using fresh
    let e : Row → Y := wellFounded_lt.fix step
    have forward {i j : Row} (ij : i<j) : (e i).val ≠ (e j).val ∧ G.Adj (e i).val (e j).val := by
      have recurrence : e j = step j (fun k _ => e k) := WellFounded.fix_eq .. 
      rw [recurrence]; exact ok j (fun k _ => e k) i ij
    have inj : Function.Injective (fun j => (e j).val) := by
      intro i j eq
      rcases lt_trichotomy i j with lt | h | gt
      · exact (False.elim ((forward lt).1 eq))
      · exact h
      · exact (False.elim ((forward gt).1 eq.symm))
    exact Or.inr ⟨⟨_,inj⟩,fun i j ne => (lt_or_gt_of_ne ne).elim (fun h => (forward h).2) (fun h => (forward h).2.symm)⟩
  · let State := {Y : Set Row // ¬ Y.Countable}
    have find (Y : State) : ∃ a ∈ Y.val, ¬{b ∈ Y.val | blue a b}.Countable := by
      by_contra! all
      exact thin ⟨Y.val,Y.property,all⟩
    choose pick mem big using find
    let initial : State := ⟨univ,cofinal_uncountable IsCofinal.univ⟩
    let next (Y : State) : State := ⟨{b ∈ Y.val | blue (pick Y) b},big Y⟩
    let states : ℕ → State := Nat.rec initial (fun _ y => next y)
    let e (n : ℕ) := pick (states n)
    have down (n : ℕ) : (states (n+1)).val ⊆ (states n).val := fun _ h => h.1
    have nested {i j : ℕ} (le : i≤j) : (states j).val ⊆ (states i).val := by
      induction le with
      | refl => exact Subset.rfl
      | step _ ih => exact (down _).trans ih
    have forward {i j : ℕ} (lt : i<j) : blue (e i) (e j) :=
      (show e j ∈ (states (i+1)).val from nested lt (mem (states j))).2
    have inj : Function.Injective e := by
      intro i j eq
      rcases lt_trichotomy i j with lt | h | gt
      · exact (False.elim ((forward lt).1 eq))
      · exact h
      · exact (False.elim ((forward gt).1 eq.symm))
    exact Or.inl ⟨⟨e,inj⟩,fun i j ne => (lt_or_gt_of_ne ne).elim (fun h => (forward h).2)
      (fun h => fun edge => (forward h).2 edge.symm)⟩

end ChoiceOmegaOne
end

section
namespace ProjectiveIndiscernibles

open Set Function

/-- Infinite Ramsey for a fixed tuple length and a finite palette. Restricting
to increasing tuples gives a single colour on an infinite subset of any
prescribed infinite set of natural numbers. -/
theorem ramseyTuples {C : Type*} [Finite C] (n : ℕ) (color : (Fin n → ℕ) → C)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ c : C, ∀ t : Fin n → ℕ, StrictMono t → (∀ i, t i ∈ T) → color t = c := by
  classical
  induction n generalizing S with
  | zero =>
    exact ⟨S,Set.Subset.rfl,hS,color Fin.elim0,fun t _ _ => congrArg color (funext fun j => j.elim0)⟩
  | succ n ih =>
    let Host := {s : Set ℕ // s.Infinite}
    let p (s : Host) := s.property.nonempty.choose
    have mem (s : Host) : p s ∈ s.val := s.property.nonempty.choose_spec
    have step (s : Host) : ∃ t : Host, (t.val ⊆ s.val ∧ ∀ z ∈ t.val, p s < z) ∧
        ∃ c : C, ∀ v : Fin n → ℕ, StrictMono v → (∀ i, v i ∈ t.val) → color (Fin.cons (p s) v) = c := by
      have tail := s.property.sdiff (Set.finite_Iic (p s))
      obtain ⟨T,ht,large,c,hc⟩ := ih (fun v => color (Fin.cons (p s) v)) _ tail
      exact ⟨⟨_,large⟩,⟨ht.trans Set.sdiff_subset,fun z hz => lt_of_not_ge (ht hz).2⟩,c,hc⟩
    choose next spec using step
    let set : ℕ → Host := Nat.rec ⟨S,hS⟩ (fun _ s => next s)
    let v (i : ℕ) := p (set i)
    have decrease : Antitone fun i => (set i).val := antitone_nat_of_succ_le fun i => (spec (set i)).1.1
    have strict : StrictMono v := strictMono_nat_of_lt_succ fun i => (spec (set i)).1.2 _ (mem (set (i+1)))
    let col (i : ℕ) := (spec (set i)).2.choose
    obtain ⟨c,large⟩ := Finite.exists_infinite_fiber col
    let idx := {i | col i = c}
    have inf : idx.Infinite := Set.infinite_coe_iff.mp large
    refine ⟨v '' idx, ?_, inf.image strict.injective.injOn,c,?_⟩
    · rintro _ ⟨j,_,rfl⟩
      exact decrease (Nat.zero_le j) (mem (set j))
    · intro t mono inside
      choose pos hpos ep using inside
      let j := pos 0
      have eq (i : Fin n) : t i.succ ∈ (set (j+1)).val := by
        have lt : j < pos i.succ := strict.lt_iff_lt.mp (by rw [show v j = t 0 from ep 0, ep]; exact mono (Fin.succ_pos i))
        rw [← ep i.succ]
        exact decrease (Nat.succ_le_of_lt lt) (mem (set _))
      have hom := (spec (set j)).2.choose_spec (Fin.tail t) (mono.comp (fun _ _ h => Nat.succ_lt_succ h)) eq
      have reassemble : Fin.cons (p (set j)) (Fin.tail t) = t := by rw [show p (set j) = t 0 from ep 0,Fin.cons_self_tail]
      exact ((congrArg color reassemble).symm.trans hom).trans (hpos 0)

end ProjectiveIndiscernibles
end

section
namespace EDMRows
open Set Function
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

def GraphSupported (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V]
    (E : Support) (X : Set V) (G : SimpleGraph V) : Prop :=
  ∀ g,Fixes I g E → ∀ x ∈ X,∀y∈X,G.Adj x y ↔ G.Adj (g • x) (g • y)

def SupportedPartition (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V]
    (X : Set V) (G : SimpleGraph V) : Prop :=
  (∃ e : ℕ ↪ V, (∀i,e i∈X) ∧ FamilySupported I (e : ℕ→V) ∧
      ∀i j,i≠j → ¬G.Adj (e i) (e j)) ∨
  ∃ Y : Set V,Y⊆X ∧ (∃ S,Admissible I S ∧ SetSupported I S Y) ∧
      ¬InternallyCountable I Y ∧ ∀ x∈Y,∀y∈Y,x≠y → G.Adj x y

abbrev Outside (S : Support) (n : ℕ) := {a : ℕ // a ∉ S n}

theorem Fixes.mul {E : Support} {g k : Group I} (hg : Fixes I g E) (hk : Fixes I k E) :
    Fixes I (g*k) E := by
  intro n a ha
  change (g n).val ((k n).val a)=a
  rw [hk _ _ ha,hg _ _ ha]

def outsideAct {S : Support} {n : ℕ} (g : Group I) (hg : Fixes I g S)
    (a : Outside S n) : Outside S n :=
  ⟨(g n).val a,fun h => a.property ((g n).val.injective (hg _ _ h) ▸ h)⟩

structure RowCopy (I : TallIdeal ℕ) {V : Type v} [MulAction (Group I) V]
    (S : Support) (X : Set V) (n : ℕ) where
  thin : I.small (S n)
  e : Outside S n ↪ V
  inside : ∀ a,e a∈X
  equivariant : ∀g (fix : Fixes I g S) a,g • e a=e (outsideAct g fix a)

theorem copy_of_mark {S : Support} {X : Set V} (stable : SetSupported I S X)
    {n a : ℕ} {y : V} (hy : y∈X) (ha : a∉S n) (thin : I.small (S n))
    (mark : ∀g : Group I,Fixes I g S → (g • y=y ↔ (g n).val a=a)) :
    Nonempty (RowCopy I S X n) := by
  let k (b : Outside S n) := swapAt I n a b.val
  have kfix (b : Outside S n) : Fixes I (k b) S := swapAt_fixes I S ha b.property
  have ka (b : Outside S n) : (k b n).val a=b := by simp [k,swapAt]
  have test (g h : Group I) (gf : Fixes I g S) (hf : Fixes I h S) :
        g • y=h • y ↔ (g n).val a=(h n).val a := by
    have m := mark (h⁻¹*g) (hf.inverse.mul gf)
    constructor
    · intro e
      have z := m.mp (show (h⁻¹*g) • y=y by rw [mul_smul,e,inv_smul_smul])
      change (h n).val.symm ((g n).val a)=a at z
      exact (h n).val.symm_apply_eq.mp z
    · intro e
      have z : ((h⁻¹*g) n).val a=a := by
        change (h n).val.symm ((g n).val a)=a;rw [e,Equiv.symm_apply_apply]
      have gy := congrArg (fun x => h • x) (m.mpr z)
      simpa only [mul_smul,smul_inv_smul] using gy
  let e (b : Outside S n) := k b • y
  refine ⟨⟨thin,⟨e,fun b c eq => Subtype.ext (by simpa only [ka] using (test _ _ (kfix b) (kfix c)).mp eq)⟩,
    fun b => stable _ (kfix b) _ hy,?_⟩⟩
  intro g gf b
  change g • (k b • y)=k (outsideAct g gf b) • y
  rw [←mul_smul]
  apply (test _ _ (gf.mul (kfix b)) (kfix _)).mpr
  change (g n).val ((k b n).val a)=_
  rw [ka,ka];rfl

theorem swap_action {S : Support} {n : ℕ} (x y : Outside S n) :
    outsideAct (swapAt I n x.val y.val) (swapAt_fixes I S x.property y.property) x=y := by
  apply Subtype.ext
  simp [outsideAct,swapAt]

theorem act_other {S : Support} {n m a b : ℕ} (ne : m≠n)
    (fix : Fixes I (swapAt I n a b) S) (z : Outside S m) :
    outsideAct (swapAt I n a b) fix z=z := by
  apply Subtype.ext
  simp [outsideAct,swapAt,ne]

theorem act_except {S : Support} {n : ℕ} (a b c : Outside S n) (ca : c≠a) (cb : c≠b) :
    outsideAct (swapAt I n a.val b.val) (swapAt_fixes I S a.property b.property) c=c := by
  apply Subtype.ext
  have h1 : c.val≠a.val := fun h => ca (Subtype.ext h)
  have h2 : c.val≠b.val := fun h => cb (Subtype.ext h)
  simp [outsideAct,swapAt,Equiv.swap_apply_of_ne_of_ne h1 h2]

end EDMRows
end

section
namespace EDMRows
open Set Function
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]
variable {X : Set V} {S : Support} {G : SimpleGraph V}

theorem row_color (gs : GraphSupported I S X G) {n} (C : RowCopy I S X n)
    (a b c d : Outside S n) (ab : a≠b) (cd : c≠d) : G.Adj (C.e a) (C.e b) ↔ G.Adj (C.e c) (C.e d) := by
  let g := swapAt I n a.val c.val
  have gf : Fixes I g S := swapAt_fixes I S a.property c.property
  let b' := outsideAct g gf b
  have gc : outsideAct g gf a=c := swap_action a c
  have cb : c≠b' := by
    intro h
    have z := congrArg Subtype.val (gc.trans h)
    exact ab (Subtype.ext ((g n).val.injective z))
  let k := swapAt I n b'.val d.val
  have kf : Fixes I k S := swapAt_fixes I S b'.property d.property
  have ka : outsideAct k kf c=c := act_except b' d c cb cd
  have kb : outsideAct k kf b'=d := swap_action b' d
  have first := gs g gf _ (C.inside a) _ (C.inside b)
  have second := gs k kf _ (C.inside c) _ (C.inside b')
  simp only [C.equivariant g gf,gc] at first
  simpa only [C.equivariant k kf,ka,kb] using first.trans second

theorem different_color (gs : GraphSupported I S X G) {m n} (mn : m≠n)
    (C : RowCopy I S X m) (D : RowCopy I S X n) (a c : Outside S m) (b d : Outside S n) :
    G.Adj (C.e a) (D.e b) ↔ G.Adj (C.e c) (D.e d) := by
  let g := swapAt I m a.val c.val
  let k := swapAt I n b.val d.val
  have gf : Fixes I g S := swapAt_fixes I S a.property c.property
  have kf : Fixes I k S := swapAt_fixes I S b.property d.property
  have first := gs g gf _ (C.inside a) _ (D.inside b)
  have second := gs k kf _ (C.inside c) _ (D.inside b)
  have ga : outsideAct g gf a=c := swap_action a c
  have gb : outsideAct g gf b=b := act_other mn.symm gf b
  simp only [C.equivariant g gf,D.equivariant g gf,ga,gb] at first
  have kc : outsideAct k kf c=c := act_other mn kf c
  have kb : outsideAct k kf b=d := swap_action b d
  simp only [C.equivariant k kf,D.equivariant k kf,kc,kb] at second
  exact first.trans second

theorem different_vertices {m n} (mn : m≠n) (C : RowCopy I S X m) (D : RowCopy I S X n)
    (a : Outside S m) (b : Outside S n) : C.e a ≠ D.e b := by
  obtain ⟨d,hd,gt⟩ := (I.infinite_complement C.thin).exists_gt a.val
  let z : Outside S m := ⟨d,hd⟩
  let g := swapAt I m a.val z.val
  have gf : Fixes I g S := swapAt_fixes I S a.property z.property
  intro eq
  have e := congrArg (fun v : V => g • v) eq
  change g • C.e a=g • D.e b at e
  rw [C.equivariant g gf,D.equivariant g gf,swap_action a z,act_other mn.symm gf b,←eq] at e
  exact gt.ne' (congrArg Subtype.val (C.e.injective e))

theorem pair_indices (H : SimpleGraph ℕ) :
    ∃ J : Set ℕ,J.Infinite ∧ ((∀i∈J,∀j∈J,i≠j → H.Adj i j) ∨
      (∀i∈J,∀j∈J,i≠j → ¬H.Adj i j)) := by
  classical
  let col (f : Fin 2→ℕ) : Bool := decide (H.Adj (f 0) (f 1))
  obtain ⟨J,_,inf,c,mono⟩ := ProjectiveIndiscernibles.ramseyTuples 2 col Set.univ Set.infinite_univ
  have inc (i j : ℕ) (hi : i∈J) (hj : j∈J) (ij : i<j) : decide (H.Adj i j)=c := by
    let v : Fin 2→ℕ := ![i,j]
    have sm : StrictMono v := Fin.strictMono_iff_lt_succ.mpr (by intro k;fin_cases k;exact ij)
    exact mono v sm (fun x => by fin_cases x <;> assumption)
  refine ⟨J,inf,?_⟩
  cases e : c
  · right
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact of_decide_eq_false ((inc i j hi hj h).trans e)
    · exact fun a => of_decide_eq_false ((inc j i hj hi h).trans e) a.symm
  · left
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact of_decide_eq_true ((inc i j hi hj h).trans e)
    · exact (of_decide_eq_true ((inc j i hj hi h).trans e)).symm

end EDMRows
end

section
namespace EDMRows
open Set Function
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]
variable {X : Set V} {G : SimpleGraph V} {S : Support}

theorem copy_pointwise {n} (C : RowCopy I S X n) (a : Outside S n) :
    Supports I (whole S {n}) (C.e a) := by
  intro g fix
  have base : Fixes I g S := by
    intro m b hb
    apply fix m b
    by_cases eq : m=n <;> simp [whole,eq,hb]
  rw [C.equivariant g base]
  apply congrArg C.e
  exact Subtype.ext (fix n a (by simp [whole]))

theorem isolated_row {n} (C : RowCopy I S X n) (ad : Admissible I S) (sg : GraphSupported I S X G)
    (bad : ¬∀a b : Outside S n,a≠b → G.Adj (C.e a) (C.e b)) : SupportedPartition I X G := by
  classical
  push_neg at bad
  obtain ⟨a,b,ab,miss⟩ := bad
  let _ : Infinite (Outside S n) := (I.infinite_complement C.thin).to_subtype
  let e := Infinite.natEmbedding (Outside S n)
  exact Or.inl ⟨e.trans C.e,fun i => C.inside _,⟨whole S {n},admissible_whole ad _,fun i => copy_pointwise C _⟩,
    fun i j ne edge => miss ((row_color sg C a b (e i) (e j) ab (e.injective.ne ne)).mpr edge)⟩

def copyUnion (r : ℕ ↪ ℕ) (C : ∀i,RowCopy I S X (r i)) (J : Set ℕ) : Set V :=
  {z | ∃i∈J,∃a : Outside S (r i),(C i).e a=z}

theorem large_union (r : ℕ ↪ ℕ) (C : ∀i,RowCopy I S X (r i)) (J : Set ℕ) (inf : J.Infinite) :
    ¬InternallyCountable I (copyUnion r C J) := by
  rintro ⟨_,T,ad,fixed⟩
  have good : ∃i∈J,I.small (T (r i)) := by
    by_contra! no
    exact inf ((ad.preimage r.injective.injOn).subset (fun i hi => no i hi))
  obtain ⟨i,hi,thin⟩ := good
  have more := I.infinite_complement (I.union (C i).thin thin)
  obtain ⟨a,ao⟩ := more.nonempty
  obtain ⟨b,bo,ab⟩ := more.exists_gt a
  have na : a∉S (r i) ∧ a∉T (r i) := not_or.mp ao
  have nb : b∉S (r i) ∧ b∉T (r i) := not_or.mp bo
  let x : Outside S (r i) := ⟨a,na.1⟩
  let y : Outside S (r i) := ⟨b,nb.1⟩
  let g := swapAt I (r i) a b
  have gs : Fixes I g S := swapAt_fixes I S na.1 nb.1
  have gt : Fixes I g T := swapAt_fixes I T na.2 nb.2
  have eq := fixed ((C i).e x) ⟨i,hi,x,rfl⟩ g gt
  have z : outsideAct g gs x=y := swap_action x y
  rw [(C i).equivariant g gs,z] at eq
  exact ab.ne' (congrArg Subtype.val ((C i).e.injective eq))

theorem uncountable_clique (ad : Admissible I S) (r : ℕ ↪ ℕ) (C : ∀i,RowCopy I S X (r i))
    (J : Set ℕ) (inf : J.Infinite)
    (inside : ∀i,∀ a b : Outside S (r i),a≠b → G.Adj ((C i).e a) ((C i).e b))
    (between : ∀i∈J,∀j∈J,i≠j → ∀ a b,G.Adj ((C i).e a) ((C j).e b)) :
    SupportedPartition I X G := by
  refine Or.inr ⟨copyUnion r C J,?_,⟨S,ad,?_⟩,large_union r C J inf,?_⟩
  · rintro _ ⟨i,_,a,rfl⟩;exact (C i).inside _
  · rintro g gf _ ⟨i,hi,a,rfl⟩;exact ⟨i,hi,outsideAct g gf a,((C i).equivariant g gf a).symm⟩
  · rintro _ ⟨i,hi,a,rfl⟩ _ ⟨j,hj,b,rfl⟩ ne
    by_cases ij : i=j
    · subst j;exact inside i a b (fun eq => ne (congrArg (C i).e eq))
    · exact between i hi j hj ij a b

theorem marks_finite (r : ℕ ↪ ℕ) (a : ℕ→ℕ) (n : ℕ) : {b | ∃ i,r i=n ∧ a i=b}.Finite := by
  by_cases hit : ∃ i,r i=n
  · obtain ⟨i,hi⟩ := hit
    apply (Set.finite_singleton (a i)).subset
    rintro _ ⟨j,hj,rfl⟩
    rw [r.injective (hj.trans hi.symm)];rfl
  · apply Set.finite_empty.subset
    rintro _ ⟨j,hj,_⟩;exact (hit ⟨j,hj⟩).elim

theorem selected_independent (ad : Admissible I S) (r : ℕ ↪ ℕ) (C : ∀i,RowCopy I S X (r i))
    (a : ∀i,Outside S (r i)) (J : Set ℕ) (inf : J.Infinite)
    (none : ∀i∈J,∀j∈J,i≠j → ¬G.Adj ((C i).e (a i)) ((C j).e (a j))) :
    SupportedPartition I X G := by
  let _ := inf.to_subtype
  let b := Infinite.natEmbedding J
  let idx := b.trans (Embedding.subtype J)
  let x (i : ℕ) := (C i).e (a i)
  have inj : Injective x := by
    intro i j eq
    by_contra ne
    exact different_vertices (r.injective.ne ne) (C i) (C j) (a i) (a j) eq
  let R (n : ℕ) := {z | ∃i,r i=n ∧ (a i).val=z}
  have ar : Admissible I R := Set.finite_empty.subset (fun n h => (h (I.finite (marks_finite r _ n))).elim)
  let E (n : ℕ) := S n ∪ R n
  have fix (i : ℕ) : Supports I E (x i) := by
    intro g gf
    have sf : Fixes I g S := fun n z h => gf n z (Or.inl h)
    change g • (C i).e (a i)=(C i).e (a i)
    rw [(C i).equivariant g sf]
    exact congrArg (C i).e (Subtype.ext (gf (r i) (a i) (Or.inr ⟨i,rfl,rfl⟩)))
  exact Or.inl ⟨idx.trans ⟨x,inj⟩,fun i => (C (idx i)).inside _,⟨E,admissible_join ad ar,fun i => fix _⟩,
    fun i j ne => none (idx i) (b i).property (idx j) (b j).property (idx.injective.ne ne)⟩

end EDMRows
end

section
namespace EDMRows
open Set Function
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

theorem normalized_base {E : Support} (ad : Admissible I E) :
    ∃ S : Support,Admissible I S ∧ Normalized I S ∧ ∀n,E n⊆S n := by
  classical
  let F := ad.toFinset
  refine ⟨whole E F,admissible_whole ad F,?_,?_⟩
  · intro n
    by_cases e : n∈F
    · exact Or.inr (by simp [whole,e])
    · left
      have h : I.small (E n) := by by_contra bad;exact e (ad.mem_toFinset.mpr bad)
      simpa [whole,e] using h
  · intro n
    by_cases e : n∈F <;> simp [whole,e]

theorem copies_of_small (dnt : SmallIndexStatement.{v}) {X : Set V} {G : SimpleGraph V}
    (E : Support) (ad : Admissible I E) (norm : Normalized I E) (sx : SetSupported I E X)
    (sg : GraphSupported I E X G) (pts : ∀x∈X,∃T,Admissible I T ∧ Supports I T x)
    (large : ¬InternallyCountable I X) (small : NoLargeFixed I X) :
    ∃S,Admissible I S ∧ GraphSupported I S X G ∧
      ∃r : ℕ ↪ ℕ,∀i,Nonempty (RowCopy I S X (r i)) := by
  classical
  obtain ⟨R,rr⟩ := exists_reserves norm
  let S : Support := fun n => E n ∪ R n
  have B {g} (gf : Fixes I g S) : Fixes I g E := fun n a h => gf n a (Or.inl h)
  have stable : SetSupported I S X := fun g gf => sx g (B gf)
  have ar : Admissible I R := Set.finite_empty.subset (fun n h => False.elim (h (rr.small n)))
  have J : {n | Nonempty (RowCopy I S X n)}.Infinite := by
    intro fin
    let F := fin.toFinset
    apply large
    apply countable_of_fixed small (whole E F) (admissible_whole ad F)
    intro x hx
    obtain ⟨T,ta,ts⟩ := pts x hx
    obtain ⟨D,core,_⟩ := least_finite_support dnt hx sx small ad ta ts norm
    apply core.1.mono
    rintro n a (old|hit)
    · by_cases e : n∈F <;> simpa [whole,e] using (show a∈E n from old)
    · obtain ⟨y,b,hy,hb,thin,mark⟩ := mark_one norm rr sx hx core (n,a) hit
      have yes := copy_of_mark stable hy hb thin mark
      have e : n∈F := fin.mem_toFinset.mpr yes
      simp [whole,e]
  let _ := J.to_subtype
  let b := Infinite.natEmbedding {n | Nonempty (RowCopy I S X n)}
  let r := b.trans (Function.Embedding.subtype _)
  exact ⟨S,admissible_join ad ar,fun g gf => sg g (B gf),r,fun i => (b i).property⟩

theorem partition_of_bigfixed {X : Set V} (G : SimpleGraph V) (big : ¬NoLargeFixed I X) :
    SupportedPartition I X G := by
  classical
  obtain ⟨E,ad,unc⟩ : ∃ E : Support,Admissible I E ∧ ¬Countable {x : V // x∈X ∧ Supports I E x} := by
    simpa [NoLargeFixed] using big
  obtain ⟨f⟩ := ChoiceOmegaOne.row_embedding unc
  let v := f.trans (Embedding.subtype _)
  have inside i : v i ∈ X := (f i).property.1
  have fixed i : Supports I E (v i) := (f i).property.2
  rcases ChoiceOmegaOne.edm_on_rows (G.comap v) with ⟨k,hk⟩|⟨k,hk⟩
  · exact Or.inl ⟨k.trans v,fun i => inside (k i),⟨E,ad,fun i => fixed (k i)⟩,hk⟩
  · let w := k.trans v
    refine Or.inr ⟨Set.range w,?_,⟨E,ad,?_⟩,?_,?_⟩
    · rintro _ ⟨i,rfl⟩;exact inside _
    · rintro g gf _ ⟨i,rfl⟩
      rw [show g • w i=w i from fixed _ g gf]
      exact ⟨i,rfl⟩
    · rintro ⟨cnt,_⟩
      have c : Countable ChoiceOmegaOne.Row := (w.codRestrict _ (fun i => Set.mem_range_self i)).injective.countable
      have co := ChoiceOmegaOne.cofinal_uncountable IsCofinal.univ
      exact co Set.countable_univ
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact hk i j (fun eq => ne (congrArg w eq))

end EDMRows
end

section
namespace EDMRows
open Set Function
variable {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]

theorem partition_of_copies {X : Set V} {G : SimpleGraph V} {S : Support} (ad : Admissible I S)
    (sg : GraphSupported I S X G) (r : ℕ ↪ ℕ) (C : ∀i,RowCopy I S X (r i)) : SupportedPartition I X G := by
  classical
  by_cases inside : ∀i,∀ a b : Outside S (r i),a≠b → G.Adj ((C i).e a) ((C i).e b)
  · let a (i) : Outside S (r i) := ⟨_,(I.infinite_complement (C i).thin).nonempty.choose_spec⟩
    let f (i) := (C i).e (a i)
    obtain ⟨J,inf,all|none⟩ := pair_indices (G.comap f)
    · refine uncountable_clique ad r C J inf inside (fun i hi j hj ne b d => ?_)
      exact (different_color sg (r.injective.ne ne) (C i) (C j) (a i) b (a j) d).mp (all i hi j hj ne)
    · exact selected_independent ad r C a J inf none
  · obtain ⟨i,hi⟩ := not_forall.mp inside
    exact isolated_row (C i) ad sg hi

/-- The internal Erdős–Dushnik–Miller conclusion in the tall ideal row action.
The external small-index hypothesis concerns the full countably infinite
symmetric group. No homogeneity or orbit structure is assumed of the graph. -/
theorem graph_principle_of_smallIndex (dnt : SmallIndexStatement.{v}) (X : Set V) (G : SimpleGraph V)
    (sym : ∃E,Admissible I E ∧ SetSupported I E X ∧ GraphSupported I E X G)
    (pts : ∀x∈X,∃T,Admissible I T ∧ Supports I T x) (large : ¬InternallyCountable I X) :
    SupportedPartition I X G := by
  classical
  by_cases small : NoLargeFixed I X
  · obtain ⟨E,ad,sx,gs⟩ := sym
    obtain ⟨B,ba,norm,sub⟩ := normalized_base ad
    have fix {g} (gf : Fixes I g B) : Fixes I g E := fun n a h => gf _ _ (sub _ h)
    obtain ⟨S,sa,sg,r,C⟩ := copies_of_small dnt B ba norm (fun g gf => sx g (fix gf))
      (fun g gf => gs g (fix gf)) pts large small
    exact partition_of_copies sa sg r (fun i => (C i).some)
  · exact partition_of_bigfixed G small

/-- The same partition theorem for a graph given directly on the subtype of its
vertices. Extension along the subtype embedding preserves every edge in X. -/
theorem subtype_principle_of_smallIndex (dnt : SmallIndexStatement.{v}) (X : Set V) (G : SimpleGraph X)
    (sym : ∃E,Admissible I E ∧ ∃ sx : SetSupported I E X,
      ∀g (gf : Fixes I g E) (x y : X),G.Adj x y ↔
        G.Adj ⟨g • x.val,sx g gf _ x.property⟩ ⟨g • y.val,sx g gf _ y.property⟩)
    (pts : ∀x∈X,∃T,Admissible I T ∧ Supports I T x) (large : ¬InternallyCountable I X) :
    SupportedPartition I X (G.map (Embedding.subtype X)) := by
  obtain ⟨E,ad,sx,sg⟩ := sym
  apply graph_principle_of_smallIndex dnt X _ ⟨E,ad,sx,?_⟩ pts large
  intro g gf x hx y hy
  have e := sg g gf ⟨x,hx⟩ ⟨y,hy⟩
  exact (SimpleGraph.map_adj_apply (f:=Embedding.subtype X) (a:=⟨x,hx⟩) (b:=⟨y,hy⟩)).trans
    (e.trans (SimpleGraph.map_adj_apply (f:=Embedding.subtype X)
      (a:=⟨g • x,sx g gf _ hx⟩) (b:=⟨g • y,sx g gf _ hy⟩)).symm)

end EDMRows
end

section
namespace EDMRows

/-- The graph principle over the supported sets of this permutation model.
The two quantifiers on supports express internality of the graph and of all
its individual vertices; they impose no restriction on its edge relation. -/
def GraphPrinciple.{v} (I : TallIdeal ℕ) : Prop :=
  ∀ (V : Type v) (_ : MulAction (Group I) V) (X : Set V) (G : SimpleGraph X),
    (∃ E, Admissible I E ∧ ∃ sx : SetSupported I E X,
      ∀ g (gf : Fixes I g E) (x y : X), G.Adj x y ↔
        G.Adj ⟨g • x.val,sx g gf _ x.property⟩ ⟨g • y.val,sx g gf _ y.property⟩) →
    (∀ x ∈ X, ∃ T, Admissible I T ∧ Supports I T x) →
    ¬InternallyCountable I X → SupportedPartition I X (G.map (Function.Embedding.subtype X))

theorem partition_for_tall_ideals.{v} (I : TallIdeal ℕ) : GraphPrinciple.{v} I :=
  fun _ _ X G => subtype_principle_of_smallIndex EDMIndex.countable_index X G

/-- The same density-zero action satisfies the strong graph theorem and has a
countable family of denumerable sets with internally uncountable union. -/
theorem density_separation.{v} : GraphPrinciple.{v} densityIdeal ∧
    (∀ (g : Group densityIdeal) n a, g • a ∈ row n ↔ a ∈ row n) ∧
    (Set.univ = ⋃ n, row n) ∧ (∀ n m, n ≠ m → Disjoint (row n) (row m)) ∧
    (∀ n, ∃ f : ℕ → Atom, Function.Injective f ∧ Set.range f = row n ∧ FamilySupported densityIdeal f) ∧
    ¬ ∃ f : Atom → ℕ, InternalInjection densityIdeal f :=
  ⟨partition_for_tall_ideals _,density_row_counterexample⟩

/-- A family indexed by a ground well-orderable type has a simultaneous
supported selection whenever none of its members contains an uncountable
pointwise-supported set. The same support works for every index. -/
theorem simultaneous_selection {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]
    {J : Type*} (X : J → Set V) (E : Support) (ad : Admissible I E)
    (sets : ∀ j, SetSupported I E (X j)) (nonempty : ∀ j, (X j).Nonempty)
    (points : ∀ j x, x ∈ X j → ∃ T, Admissible I T ∧ Supports I T x)
    (small : ∀ j, NoLargeFixed I (X j)) :
    ∃ f : J → V, (∀ j, f j ∈ X j) ∧ FamilySupported I f := by
  classical
  obtain ⟨B,ab,norm,inc⟩ := normalized_base ad
  obtain ⟨R,rr⟩ := exists_reserves norm
  let S : Support := fun n => B n ∪ R n
  have as : Admissible I S := admissible_join ab (Set.finite_empty.subset (fun n bad => bad (rr.small n)))
  have one (j : J) : ∃ y ∈ X j, Supports I S y := by
    obtain ⟨x,hx⟩ := nonempty j
    obtain ⟨D,da,dx⟩ := points j x hx
    have xs : SetSupported I B (X j) := fun g gf => sets j g (fun n a ha => gf n a (inc n ha))
    obtain ⟨K,hk,_⟩ := least_finite_support EDMIndex.countable_index hx xs (small j) ab da dx norm
    obtain ⟨g,gf,place⟩ := rr.place K (fun _ h => hk.disjoint_base h)
    refine ⟨g • x,xs g gf _ hx,(points_transport hk.1 g gf).mono ?_⟩
    rintro n a (hb|hp)
    · exact Or.inl hb
    · obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp hp
      exact Or.inr ((congrArg (fun z : Atom => z.2 ∈ R z.1) eq).mp (place b hb))
  choose f hf hs using one
  exact ⟨f,hf,S,as,hs⟩

/-- In particular, a supported family of nonempty internally countable sets
with a ground well-ordered index admits an internally supported choice map. -/
theorem choice_for_countable_sets {I : TallIdeal ℕ} {V : Type v} [MulAction (Group I) V]
    {J : Type*} (X : J → Set V) (E : Support) (ad : Admissible I E)
    (sets : ∀ j, SetSupported I E (X j)) (nonempty : ∀ j, (X j).Nonempty)
    (count : ∀ j, InternallyCountable I (X j)) :
    ∃ f : J → V, (∀ j, f j ∈ X j) ∧ FamilySupported I f := by
  apply simultaneous_selection X E ad sets nonempty
  · intro j x hx
    obtain ⟨_,B,bad,hb⟩ := count j
    exact ⟨B,bad,hb _ hx⟩
  · intro j B _
    letI := (count j).1
    exact (Set.inclusion_injective (show {z | z ∈ X j ∧ Supports I B z} ⊆ X j from
      fun _ h => h.1)).countable

end EDMRows
end

end DensitySeparation
