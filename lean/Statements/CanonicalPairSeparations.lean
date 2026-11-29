module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Bits
public import Mathlib.Order.MinMax
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image

@[expose] public section
noncomputable section
namespace CanonicalSeparation

section
namespace HajnalProducts

/-- The pointwise stabilizer of the parameters common to both graphs. -/
def stab (S : Finset ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | ∀ a ∈ S, g a = a}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh a ha => by change g (h a) = a; rw [hh a ha,hg a ha]
  inv_mem' := fun {g} hg a ha => g.injective (by simpa using (hg a ha).symm)

def Supports {S : Finset ℕ} {X : Type*} [MulAction (stab S) X] (T : Finset ℕ) (x : X) : Prop :=
  ∀ g : stab S, (∀ a ∈ T, g.val a = a) → g • x = x

def Nominal (S : Finset ℕ) (X : Type*) [MulAction (stab S) X] : Prop :=
  ∀ x : X, ∃ T, Supports (S := S) T x

theorem agree_on_support {S T : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    {x : X} (hs : Supports (S := S) T x) {g h : stab S} (eq : ∀ a ∈ T, g.val a = h.val a) :
    g • x = h • x := by
  have hh := hs (h⁻¹*g) fun a ha => by
    change h.val.symm (g.val a) = a
    rw [eq a ha,Equiv.symm_apply_apply]
  simpa [mul_smul] using congrArg (h • ·) hh

structure Placement (S : Finset ℕ) where
  place : ℕ → ℕ
  inj : Function.Injective place
  fixed : ∀ a ∈ S, place a = a

theorem Placement.realize {S : Finset ℕ} (f : Placement S) (T : Finset ℕ) :
    ∃ g : stab S, ∀ a ∈ T, g.val a = f.place a := by
  let U := S ∪ T
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair (fun a : U => a.val)
    (fun a : U => f.place a.val) Subtype.val_injective (f.inj.comp Subtype.val_injective)
  have e (a : ℕ) (ha : a ∈ U) : g a = f.place a := hg ⟨a,ha⟩
  exact ⟨⟨g,fun a ha => (e a (Finset.mem_union_left _ ha)).trans (f.fixed a ha)⟩,
    fun a ha => e a (Finset.mem_union_right _ ha)⟩

/-- Injective changes of atom names act on finite-support objects by any
permutation realizing the injection on a support. -/
noncomputable def Placement.rename {S : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    (f : Placement S) (nom : Nominal S X) (x : X) : X :=
  (f.realize (nom x).choose).choose • x

theorem Placement.rename_eq {S T : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    (f : Placement S) (nom : Nominal S X) {x : X} (hs : Supports (S := S) T x) (g : stab S)
    (hg : ∀ a ∈ T, g.val a = f.place a) : f.rename nom x = g • x := by
  let U := (nom x).choose
  obtain ⟨h,hh⟩ := f.realize (U ∪ T)
  trans h • x
  · apply agree_on_support (nom x).choose_spec
    intro a ha
    exact ((f.realize U).choose_spec a ha).trans (hh a (Finset.mem_union_left _ ha)).symm
  · apply agree_on_support hs
    intro a ha
    exact (hh a (Finset.mem_union_right _ ha)).trans (hg a ha).symm

theorem Placement.joint {S : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    (f : Placement S) (nom : Nominal S X) (x y : X) :
    ∃ g : stab S, f.rename nom x = g • x ∧ f.rename nom y = g • y := by
  obtain ⟨g,hg⟩ := f.realize ((nom x).choose ∪ (nom y).choose)
  exact ⟨g,f.rename_eq nom (nom x).choose_spec g (fun a ha => hg a (Finset.mem_union_left _ ha)),
    f.rename_eq nom (nom y).choose_spec g (fun a ha => hg a (Finset.mem_union_right _ ha))⟩

end HajnalProducts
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
namespace FraenkelRamsey
open Equiv Function Set HajnalProducts

abbrev Fresh (P : Finset ℕ) := {a : ℕ // a ∉ P}
abbrev Fixes {S : Finset ℕ} (P : Finset ℕ) (g : stab S) := ∀ i ∈ P, g.val i = i

def exchange {S P : Finset ℕ} (sp : S ⊆ P) (a b : Fresh P) : stab S :=
  ⟨swap a.val b.val,fun i hi => swap_apply_of_ne_of_ne (fun e => a.property (e ▸ sp hi))
    (fun e => b.property (e ▸ sp hi))⟩

theorem exchangeFix {S P : Finset ℕ} (sp : S ⊆ P) (a b : Fresh P) : Fixes P (exchange sp a b) :=
  fun i hi => swap_apply_of_ne_of_ne (fun e => a.property (e ▸ hi)) (fun e => b.property (e ▸ hi))

def moved {S P : Finset ℕ} (g : stab S) (h : Fixes P g) (a : Fresh P) : Fresh P :=
  ⟨g.val a.val,fun eq => a.property ((g.val.injective (h _ eq)) ▸ eq)⟩

theorem leastSupport {S : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    {x : X} (supported : ∃ T, Supports (S := S) T x) (moves : ∃ g : stab S, g • x ≠ x) :
    ∃ D a, a ∈ D ∧ a ∉ S ∧ Supports (S := S) D x ∧ ¬ Supports (S := S) (D.erase a) x := by
  classical
  let Q (k : ℕ) := ∃ D : Finset ℕ, D.card = k ∧ Supports (S := S) D x
  have ex : ∃ k, Q k := supported.elim fun D h => ⟨D.card,D,rfl,h⟩
  obtain ⟨D,hd,hs⟩ := Nat.find_spec ex
  obtain ⟨g,hg⟩ := moves
  have nonempty : D.Nonempty := by
    by_contra! e
    exact hg (hs g (by simp [e]))
  obtain ⟨a,ha⟩ := nonempty
  have bad : ¬ Supports (S := S) (D.erase a) x := by
    intro h
    have less := Finset.card_erase_lt_of_mem ha
    exact Nat.find_min ex (hd ▸ less) ⟨_,rfl,h⟩
  have outside : a ∉ S := by
    intro mem
    apply bad
    intro v hv
    apply hs v
    intro z hz
    by_cases eq : z = a
    · exact eq ▸ v.property a mem
    · exact hv _ (Finset.mem_erase.mpr ⟨eq,hz⟩)
  exact ⟨D,a,ha,outside,hs,bad⟩

theorem orbitLine {S : Finset ℕ} {X : Type*} [MulAction (stab S) X] {x : X}
    (sx : ∃ D, Supports (S := S) D x) (moves : ∃ g : stab S, g • x ≠ x) :
    ∃ (P : Finset ℕ) (_ : S ⊆ P) (u : Fresh P ↪ X),
      ∀ (g : stab S) (fix : Fixes P g) b, g • u b = u (moved g fix b) := by
  classical
  obtain ⟨D,a,ha,as,ds,bad⟩ := leastSupport sx moves
  let P := S ∪ D.erase a
  have sp : S ⊆ P := Finset.subset_union_left
  let A : Fresh P := ⟨a,by simp [P,as]⟩
  have agree {g k : stab S} (fg : Fixes P g) (fk : Fixes P k) (atA : g.val a = k.val a) :
      g • x = k • x := by
    apply agree_on_support ds
    intro y hy
    by_cases e : y = a
    · simpa [e] using atA
    · have yp : y ∈ P := Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,hy⟩)
      exact (fg _ yp).trans (fk _ yp).symm
  have separates (g : stab S) (fg : Fixes P g) (gx : g • x = x) : g.val a = a := by
    by_contra neq
    apply bad
    intro k fk
    have fk' : Fixes P k := fun i hi => (Finset.mem_union.mp hi).elim (k.property i) (fk i)
    by_cases ka : k.val a = a
    · exact (agree fk' (g := k) (k := 1) (fun _ _ => rfl) ka).trans (one_smul _ x)
    let b := moved g fg A
    let c := moved k fk' A
    let t := exchange sp b c
    have tp := exchangeFix sp b c
    have ta : t.val a = a := swap_apply_of_ne_of_ne (Ne.symm neq) (Ne.symm ka)
    have tx : t • x = x := (agree tp (k := 1) (fun _ _ => rfl) ta).trans (one_smul _ x)
    have tf : Fixes P (t*g) := fun i hi => by change t.val (g.val i) = i; rw [fg _ hi,tp _ hi]
    have same : (t*g).val a = k.val a := swap_apply_left b.val c.val
    calc k • x = (t*g) • x := (agree tf fk' same).symm
         _ = x := by rw [mul_smul,gx,tx]
  let v (b : Fresh P) := (exchange sp A b) • x
  have vi : Injective v := by
    intro b c eq
    let k := exchange sp A c
    let g := exchange sp A b
    have kg : Fixes P (k⁻¹*g) := fun i hi => by
      change k.val.symm (g.val i) = i
      rw [exchangeFix sp A b i hi]
      exact k.val.injective (by simpa using (exchangeFix sp A c i hi).symm)
    have fixed : (k⁻¹*g) • x = x := by
      rw [mul_smul,show g • x = k • x from eq,inv_smul_smul]
    have result := congrArg k.val (separates _ kg fixed)
    change k.val (k.val.symm (g.val a)) = k.val a at result
    rw [k.val.apply_symm_apply] at result
    exact Subtype.ext (by simpa [g,k,exchange,A] using result)
  refine ⟨P,sp,⟨v,vi⟩,?_⟩
  intro g fg b
  change g • ((exchange sp A b) • x) = (exchange sp A (moved g fg b)) • x
  rw [← mul_smul]
  apply agree _ (exchangeFix sp A (moved g fg b)) _
  · intro i hi
    change g.val ((exchange sp A b).val i) = i
    rw [exchangeFix sp A b i hi,fg _ hi]
  · change g.val (swap a b.val a) = swap a (g.val b.val) a
    simp

end FraenkelRamsey
end

section
namespace FraenkelRamsey
open Set Function Equiv HajnalProducts

theorem liftFinite {A X : Type*} (u : A ↪ X) (s : Finset X) (hs : (s : Set X) ⊆ range u) :
    ∃ t : Finset A, t.map u = s := by
  classical
  refine ⟨s.preimage u u.injective.injOn,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp ha
  · intro hx
    obtain ⟨a,rfl⟩ := hs hx
    exact Finset.mem_map.mpr ⟨a,Finset.mem_preimage.mpr hx,rfl⟩

def Mono {X C : Type*} (n : ℕ) (c : Finset X → C) (Y : Set X) :=
  ∀ s : Finset X, (s : Set X) ⊆ Y → s.card = n →
  ∀ t : Finset X, (t : Set X) ⊆ Y → t.card = n → c s = c t

theorem groundRamsey {X C : Type*} [Infinite X] [Finite C] (n : ℕ) (c : Finset X → C) :
    ∃ Y : Set X, Y.Infinite ∧ Mono n c Y := by
  classical
  let u := Infinite.natEmbedding X
  let col (t : Fin n → ℕ) := c ((Finset.univ.image t).map u)
  obtain ⟨T,_,large,k,hk⟩ := ProjectiveIndiscernibles.ramseyTuples n col univ infinite_univ
  refine ⟨u '' T,large.image u.injective.injOn,?_⟩
  have color (s : Finset X) (hs : (s : Set X) ⊆ u '' T) (sn : s.card = n) : c s = k := by
    obtain ⟨v,eq⟩ := liftFinite u s (hs.trans (Set.image_subset_range ..))
    have vn : v.card = n := by simpa [← eq] using sn
    have incl (i) (hi : i ∈ v) : i ∈ T := by
      have h : u i ∈ s := eq ▸ Finset.mem_map.mpr ⟨_,hi,rfl⟩
      obtain ⟨j,hj,ej⟩ := hs h
      exact u.injective ej ▸ hj
    have hh := hk (v.orderEmbOfFin vn) (v.orderEmbOfFin vn).strictMono
      (fun i => incl _ ((v.orderIsoOfFin vn i).property))
    simpa [col,Finset.image_orderEmbOfFin_univ,eq] using hh
  exact fun s hs sn t ht tn => (color s hs sn).trans (color t ht tn).symm

theorem rangeRamsey {S P : Finset ℕ} {X C : Type*} [MulAction (stab S) X] (sp : S ⊆ P)
    (u : Fresh P ↪ X) (equ : ∀ (g : stab S) (fg : Fixes P g) b, g • u b = u (moved g fg b))
    (n : ℕ) (c : Finset X → C) (inv : ∀ (g : stab S) t, c (t.map (MulAction.toPerm g).toEmbedding) = c t) :
    (range u).Infinite ∧ (∀ (g : stab S), Fixes P g → ∀ x ∈ range u, g • x ∈ range u) ∧
    Mono n c (range u) := by
  classical
  have fi : Infinite (Fresh P) := Set.infinite_coe_iff.mpr ((Set.infinite_univ.sdiff P.finite_toSet).mono (fun _ h => h.2))
  refine ⟨Set.infinite_range_of_injective u.injective,?_,?_⟩
  · rintro g fg _ ⟨b,rfl⟩
    exact ⟨_,(equ g fg b).symm⟩
  · intro s hs sn t ht tn
    obtain ⟨a,rfl⟩ := liftFinite u s hs
    obtain ⟨b,rfl⟩ := liftFinite u t ht
    obtain ⟨π,hπ⟩ := Perm.exists_map_finset_eq a b (by simpa using sn.trans tn.symm)
    let σ : Perm ℕ := π.extendDomain (Equiv.refl (Fresh P))
    have fix (i) (hi : i ∈ P) : σ i = i :=
      Perm.extendDomain_apply_not_subtype π _ (not_not.mpr hi)
    let g : stab S := ⟨σ,fun i hi => fix i (sp hi)⟩
    have acted (i : Fresh P) : moved g fix i = π i := by
      apply Subtype.ext
      exact Perm.extendDomain_apply_image π (Equiv.refl (Fresh P)) i
    have maps : (a.map u).map (MulAction.toPerm g).toEmbedding = b.map u := by
      rw [← hπ,Finset.map_map,Finset.map_map]
      congr 1
      apply Embedding.ext
      intro i
      exact (equ g fix i).trans (congrArg u (acted i))
    exact (inv g (a.map u)).symm.trans (congrArg c maps)

theorem globalFiniteRamsey (S : Finset ℕ) {X C : Type*} [MulAction (stab S) X] [Infinite X] [Finite C]
    (nom : Nominal S X) (n : ℕ) (c : Finset X → C)
    (inv : ∀ (g : stab S) t, c (t.map (MulAction.toPerm g).toEmbedding) = c t) :
    ∃ (Y : Set X) (P : Finset ℕ), Y.Infinite ∧
      (∀ (g : stab S), Fixes P g → ∀ x ∈ Y, g • x ∈ Y) ∧ Mono n c Y := by
  classical
  by_cases fixed : ∀ g : stab S, ∀ x : X, g • x = x
  · obtain ⟨Y,large,hom⟩ := groundRamsey n c
    exact ⟨Y,∅,large,fun g _ x hx => (fixed g x).symm ▸ hx,hom⟩
  · push Not at fixed
    obtain ⟨g,x,mv⟩ := fixed
    obtain ⟨P,sp,u,he⟩ := orbitLine (nom x) ⟨g,mv⟩
    exact ⟨range u,P,rangeRamsey sp u he n c inv⟩

/-- A supported order on an infinite subset of the atoms would be
preserved by a transposition interchanging two of its points. -/
theorem atomsHaveNoOrderedInfiniteSubset (S : Finset ℕ) (Y : Set ℕ) (inf : Y.Infinite) :
    ¬ ∃ R : ℕ → ℕ → Prop,
        IsStrictTotalOrder Y (fun a b => R a.val b.val) ∧
        ∀ g : stab S, ∀ a ∈ Y, ∀ b ∈ Y, R a b → R (g.val a) (g.val b) := by
  classical
  rintro ⟨R,order,stable⟩
  let T := Y \ (S : Set ℕ)
  have tt : T.Infinite := inf.sdiff S.finite_toSet
  obtain ⟨a,ha⟩ := tt.nonempty
  obtain ⟨b,hb,out⟩ := (tt.sdiff (Set.finite_singleton a)).nonempty
  have ne : b ≠ a := fun e => out (e ▸ Set.mem_singleton a)
  let v : stab S := exchange (P := S) (fun _ h => h) ⟨a,ha.2⟩ ⟨b,hb.2⟩
  have fa : v.val a = b := swap_apply_left _ _
  have fb : v.val b = a := swap_apply_right _ _
  let x : Y := ⟨a,ha.1⟩
  let y : Y := ⟨b,hb.1⟩
  have no (ab : R a b) : False := by
    have ba := stable v _ ha.1 _ hb.1 ab
    rw [fa,fb] at ba
    exact @irrefl_of _ (fun p q : Y => R p.val q.val) _ x
      (@IsTrans.trans _ (fun p q : Y => R p.val q.val) _ x y x ab ba)
  have no' (ba : R b a) : False := by
    have ab := stable v _ hb.1 _ ha.1 ba
    rw [fb,fa] at ab
    exact no ab
  exact ne (congrArg Subtype.val (@Std.Trichotomous.trichotomous _ (fun p q : Y => R p.val q.val) _ y x no' no))

end FraenkelRamsey
end

section
namespace TripleCanon

structure Pair (X : Type*) [LT X] where
  lo : X
  hi : X
  valid : lo < hi
  deriving DecidableEq

abbrev Edges (X : Type*) := X → X → X → Bool

def Pair.map {X Y : Type*} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (p : Pair X) : Pair Y :=
  ⟨f p.lo, f p.hi, f.strictMono p.valid⟩

def four {X : Type*} (H : Edges X) (a b c d : X) : Nat :=
  (H a b c).toNat + 2 * (H a b d).toNat + 4 * (H a c d).toNat + 8 * (H b c d).toNat

def disjointCode {X : Type*} [LinearOrder X] (H : Edges X) (a b c d : X) : Nat :=
  if b < c then 7 + four H a b c d
  else if b < d then 23 + four H a c b d
  else 39 + four H a c d b

/-- The complete ordered induced triple-system type of an unordered pair of increasing pairs.
Zero is coincidence, 1–2 a common first endpoint, 3–4 a common last endpoint,
5–6 a cross-role overlap, and 7–54 the three disjoint order patterns. -/
def code {X : Type*} [LinearOrder X] (H : Edges X) (p q : Pair X) : Nat :=
  if p.lo = q.lo then
    if p.hi = q.hi then 0 else 1 + (H p.lo (min p.hi q.hi) (max p.hi q.hi)).toNat
  else if p.hi = q.hi then 3 + (H (min p.lo q.lo) (max p.lo q.lo) p.hi).toNat
  else if p.hi = q.lo then 5 + (H p.lo p.hi q.hi).toNat
  else if q.hi = p.lo then 5 + (H q.lo q.hi p.hi).toNat
  else if p.lo < q.lo then disjointCode H p.lo p.hi q.lo q.hi
  else disjointCode H q.lo q.hi p.lo p.hi

theorem smallBit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem fourBound {X} (H : Edges X) (a b c d : X) : four H a b c d ≤ 15 := by
  have := smallBit (H a b c)
  have := smallBit (H a b d)
  have := smallBit (H a c d)
  have := smallBit (H b c d)
  unfold four
  omega

theorem disjointBound {X} [LinearOrder X] (H : Edges X) (a b c d : X) :
    7 ≤ disjointCode H a b c d ∧ disjointCode H a b c d ≤ 54 := by
  unfold disjointCode
  split
  · have := fourBound H a b c d
    omega
  split
  · have := fourBound H a c b d
    omega
  · have := fourBound H a c d b
    omega

theorem codeShape {X} [LinearOrder X] (H : Edges X) (p q : Pair X) :
    let c := code H p q
    c ≤ 54 ∧ (c = 0 ↔ p = q) ∧ (1 ≤ c ∧ c ≤ 2 ↔ p.lo = q.lo ∧ p ≠ q) ∧
    (3 ≤ c ∧ c ≤ 4 ↔ p.hi = q.hi ∧ p ≠ q) := by
  have ext : p = q ↔ p.lo = q.lo ∧ p.hi = q.hi := by
    cases p; cases q; simp
  simp only [code,ext]
  split <;> rename_i e
  · split <;> rename_i f
    · exact ⟨by decide,⟨fun _ => ⟨e,f⟩,fun _ => rfl⟩,by simp [ext.mpr ⟨e,f⟩],by simp [ext.mpr ⟨e,f⟩]⟩
    · have := smallBit (H q.lo (min p.hi q.hi) (max p.hi q.hi))
      have ne : p ≠ q := fun h => f (congrArg Pair.hi h)
      simp [e,f,ne]; omega
  · split <;> rename_i f
    · have := smallBit (H (min p.lo q.lo) (max p.lo q.lo) q.hi)
      have ne : p ≠ q := fun h => e (congrArg Pair.lo h)
      simp [e,f,ne]; omega
    · simp only [e,f,false_and,iff_false]
      split
      · have := smallBit (H p.lo p.hi q.hi); omega
      split
      · have := smallBit (H q.lo q.hi p.hi); omega
      split
      · have := disjointBound H p.lo p.hi q.lo q.hi; omega
      · have := disjointBound H q.lo q.hi p.lo p.hi; omega

theorem mapCode {X Y} [LinearOrder X] [LinearOrder Y] (H : Edges X) (K : Edges Y)
    (f : X ↪o Y) (h : ∀ a b c, K (f a) (f b) (f c) = H a b c) (p q : Pair X) :
    code K (p.map f) (q.map f) = code H p q := by
  simp only [code,Pair.map,disjointCode,four,f.injective.eq_iff,f.lt_iff_lt,← f.monotone.map_min,
    ← f.monotone.map_max,h]

def samplePair : Fin 10 → Pair (Fin 5) :=
  ![⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨0,3,by decide⟩,⟨0,4,by decide⟩,
    ⟨1,2,by decide⟩,⟨1,3,by decide⟩,⟨1,4,by decide⟩,
    ⟨2,3,by decide⟩,⟨2,4,by decide⟩,⟨3,4,by decide⟩]

/-- Only the values on increasing triples are used. -/
def sampleGraph (mask : Nat) : Edges (Fin 5) := fun a b c =>
  if a = b ∨ b = c ∨ c = a then false else
    let lo := min a.val (min b.val c.val)
    let hi := max a.val (max b.val c.val)
    let mid := a.val + b.val + c.val - lo - hi
    mask.testBit (lo + mid * (mid - 1) / 2 + hi * (hi - 1) * (hi - 2) / 6)

structure Diagram where
  mask : Nat
  left : Fin 10
  center : Fin 10
  right : Fin 10

def diagrams : Array Diagram := #[
  ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩,
  ⟨0,0,2,1⟩, ⟨1,0,2,1⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩,
  ⟨3,1,0,2⟩, ⟨7,0,2,1⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩,
  ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,2,7,5⟩, ⟨2,2,7,5⟩,
  ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨6,5,2,7⟩, ⟨14,2,7,5⟩,
  ⟨0,4,0,5⟩, ⟨8,4,0,5⟩, ⟨0,1,7,4⟩, ⟨1,1,7,4⟩,
  ⟨3,4,0,5⟩, ⟨11,4,0,5⟩, ⟨12,1,7,4⟩, ⟨13,1,7,4⟩,
  ⟨0,0,9,1⟩, ⟨1,0,9,1⟩, ⟨0,1,9,4⟩, ⟨1,1,9,4⟩,
  ⟨1,7,0,8⟩, ⟨7,0,9,1⟩, ⟨3,8,0,9⟩, ⟨13,1,9,4⟩,
  ⟨18,7,0,8⟩, ⟨49,0,9,1⟩, ⟨16,8,0,9⟩, ⟨97,1,9,4⟩,
  ⟨19,7,0,8⟩, ⟨55,0,9,1⟩, ⟨19,8,0,9⟩, ⟨109,1,9,4⟩,
  ⟨36,7,0,8⟩, ⟨129,0,9,1⟩, ⟨160,8,0,9⟩, ⟨385,1,9,4⟩,
  ⟨37,7,0,8⟩, ⟨135,0,9,1⟩, ⟨163,8,0,9⟩, ⟨397,1,9,4⟩,
  ⟨54,7,0,8⟩, ⟨177,0,9,1⟩, ⟨176,8,0,9⟩, ⟨481,1,9,4⟩,
  ⟨55,7,0,8⟩, ⟨183,0,9,1⟩, ⟨179,8,0,9⟩, ⟨493,1,9,4⟩,
  ⟨72,7,0,8⟩, ⟨584,7,0,8⟩, ⟨320,8,0,9⟩, ⟨513,1,9,4⟩,
  ⟨73,7,0,8⟩, ⟨585,7,0,8⟩, ⟨323,8,0,9⟩, ⟨525,1,9,4⟩,
  ⟨90,7,0,8⟩, ⟨602,7,0,8⟩, ⟨336,8,0,9⟩, ⟨609,1,9,4⟩,
  ⟨91,7,0,8⟩, ⟨603,7,0,8⟩, ⟨339,8,0,9⟩, ⟨621,1,9,4⟩,
  ⟨108,7,0,8⟩, ⟨620,7,0,8⟩, ⟨480,8,0,9⟩, ⟨897,1,9,4⟩,
  ⟨109,7,0,8⟩, ⟨621,7,0,8⟩, ⟨483,8,0,9⟩, ⟨909,1,9,4⟩,
  ⟨126,7,0,8⟩, ⟨638,7,0,8⟩, ⟨496,8,0,9⟩, ⟨993,1,9,4⟩,
  ⟨127,7,0,8⟩, ⟨639,7,0,8⟩, ⟨499,8,0,9⟩, ⟨1005,1,9,4⟩,
  ⟨0,1,6,2⟩, ⟨4,1,6,2⟩, ⟨0,2,8,5⟩, ⟨2,2,8,5⟩,
  ⟨1,5,1,6⟩, ⟨7,1,6,2⟩, ⟨6,6,2,8⟩, ⟨14,2,8,5⟩,
  ⟨16,1,6,2⟩, ⟨20,1,6,2⟩, ⟨48,6,2,8⟩, ⟨98,2,8,5⟩,
  ⟨19,1,6,2⟩, ⟨23,1,6,2⟩, ⟨54,6,2,8⟩, ⟨110,2,8,5⟩,
  ⟨36,5,1,6⟩, ⟨164,1,6,2⟩, ⟨128,6,2,8⟩, ⟨192,6,2,8⟩,
  ⟨37,5,1,6⟩, ⟨167,1,6,2⟩, ⟨134,6,2,8⟩, ⟨198,6,2,8⟩,
  ⟨54,5,1,6⟩, ⟨180,1,6,2⟩, ⟨176,6,2,8⟩, ⟨240,6,2,8⟩,
  ⟨55,5,1,6⟩, ⟨183,1,6,2⟩, ⟨182,6,2,8⟩, ⟨246,6,2,8⟩,
  ⟨72,5,1,6⟩, ⟨324,1,6,2⟩, ⟨512,2,8,5⟩, ⟨514,2,8,5⟩,
  ⟨73,5,1,6⟩, ⟨327,1,6,2⟩, ⟨524,2,8,5⟩, ⟨526,2,8,5⟩,
  ⟨90,5,1,6⟩, ⟨340,1,6,2⟩, ⟨608,2,8,5⟩, ⟨610,2,8,5⟩,
  ⟨91,5,1,6⟩, ⟨343,1,6,2⟩, ⟨620,2,8,5⟩, ⟨622,2,8,5⟩,
  ⟨108,5,1,6⟩, ⟨364,5,1,6⟩, ⟨896,2,8,5⟩, ⟨898,2,8,5⟩,
  ⟨109,5,1,6⟩, ⟨365,5,1,6⟩, ⟨902,6,2,8⟩, ⟨910,2,8,5⟩,
  ⟨126,5,1,6⟩, ⟨382,5,1,6⟩, ⟨944,6,2,8⟩, ⟨994,2,8,5⟩,
  ⟨127,5,1,6⟩, ⟨383,5,1,6⟩, ⟨950,6,2,8⟩, ⟨1006,2,8,5⟩,
  ⟨0,2,4,3⟩, ⟨8,4,3,5⟩, ⟨0,3,7,6⟩, ⟨8,5,3,7⟩,
  ⟨1,2,4,3⟩, ⟨11,4,3,5⟩, ⟨6,5,3,7⟩, ⟨14,5,3,7⟩,
  ⟨16,4,3,5⟩, ⟨24,4,3,5⟩, ⟨48,5,3,7⟩, ⟨56,5,3,7⟩,
  ⟨19,2,4,3⟩, ⟨27,4,3,5⟩, ⟨54,5,3,7⟩, ⟨62,5,3,7⟩,
  ⟨36,2,4,3⟩, ⟨164,2,4,3⟩, ⟨128,5,3,7⟩, ⟨136,5,3,7⟩,
  ⟨37,2,4,3⟩, ⟨165,2,4,3⟩, ⟨134,5,3,7⟩, ⟨142,5,3,7⟩,
  ⟨54,2,4,3⟩, ⟨182,2,4,3⟩, ⟨176,5,3,7⟩, ⟨184,5,3,7⟩,
  ⟨55,2,4,3⟩, ⟨183,2,4,3⟩, ⟨182,5,3,7⟩, ⟨190,5,3,7⟩,
  ⟨72,2,4,3⟩, ⟨200,2,4,3⟩, ⟨512,3,7,6⟩, ⟨528,3,7,6⟩,
  ⟨73,2,4,3⟩, ⟨201,2,4,3⟩, ⟨524,3,7,6⟩, ⟨540,3,7,6⟩,
  ⟨90,2,4,3⟩, ⟨218,2,4,3⟩, ⟨608,3,7,6⟩, ⟨624,3,7,6⟩,
  ⟨91,2,4,3⟩, ⟨219,2,4,3⟩, ⟨620,3,7,6⟩, ⟨636,3,7,6⟩,
  ⟨108,2,4,3⟩, ⟨236,2,4,3⟩, ⟨896,3,7,6⟩, ⟨904,5,3,7⟩,
  ⟨109,2,4,3⟩, ⟨237,2,4,3⟩, ⟨902,5,3,7⟩, ⟨910,5,3,7⟩,
  ⟨126,2,4,3⟩, ⟨254,2,4,3⟩, ⟨944,5,3,7⟩, ⟨952,5,3,7⟩,
  ⟨127,2,4,3⟩, ⟨255,2,4,3⟩, ⟨950,5,3,7⟩, ⟨958,5,3,7⟩
]

def witness (c : Fin 55) (d : Fin 4) : Diagram :=
  diagrams[4*c.val + d.val]?.getD ⟨0,0,0,0⟩

def Wanted (c d : Nat) : Prop := c ≠ 0 ∧ (c ≤ 2 → d ≤ 2) ∧ (3 ≤ c ∧ c ≤ 4 → 3 ≤ d)

instance (c d : Nat) : Decidable (Wanted c d) := by unfold Wanted; infer_instance

/-- Every permissible implication has an explicit five-point certificate.
The kernel checks all triple patterns in this finite table. -/
theorem checkDiagrams : ∀ (c : Fin 55) (d : Fin 4), Wanted c.val (d.val+1) →
    let w := witness c d
    let p := samplePair w.left
    let q := samplePair w.center
    let r := samplePair w.right
    code (sampleGraph w.mask) p q = c.val ∧ code (sampleGraph w.mask) r q = c.val ∧
      code (sampleGraph w.mask) p r = d.val+1 := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 0 in
  decide +kernel

section
variable {X : Type*} [LinearOrder X]

/-- The age realizes every ordered triple system on five points. -/
def RealizesFive (H : Edges X) : Prop :=
  ∀ mask, ∃ f : Fin 5 ↪o X, ∀ a b c, H (f a) (f b) (f c) = sampleGraph mask a b c

/-- Ultrahomogeneity on induced diagrams containing two pairs. An automorphism
may exchange the two pairs since the four-point code forgets their ordering. -/
def PairHomogeneous (H : Edges X) : Prop := ∀ a b p q : Pair X, code H a b = code H p q →
  ∃ f : X ≃o X, (∀ i j k, H (f i) (f j) (f k) = H i j k) ∧
    ((a.map f.toOrderEmbedding = p ∧ b.map f.toOrderEmbedding = q) ∨
     (a.map f.toOrderEmbedding = q ∧ b.map f.toOrderEmbedding = p))

def Invariant (H : Edges X) (E : Pair X → Pair X → Prop) : Prop :=
  ∀ f : X ≃o X, (∀ i j k, H (f i) (f j) (f k) = H i j k) →
    ∀ a b, E a b → E (a.map f.toOrderEmbedding) (b.map f.toOrderEmbedding)

theorem transfer {H : Edges X} {E : Pair X → Pair X → Prop} (hom : PairHomogeneous H)
    (inv : Invariant H E) (equ : Equivalence E) {a b p q} (same : code H a b = code H p q)
    (h : E a b) : E p q := by
  obtain ⟨f,pres,hits⟩ := hom a b p q same
  have hh := inv f pres a b h
  rcases hits with ⟨u,v⟩ | ⟨u,v⟩
  · rwa [u,v] at hh
  · rw [u,v] at hh
    exact equ.symm hh

theorem bridge {H : Edges X} {E : Pair X → Pair X → Prop} (age : RealizesFive H)
    (hom : PairHomogeneous H) (inv : Invariant H E) (equ : Equivalence E)
    {a b p q} (ab : E a b) (lo : 1 ≤ code H p q) (hi : code H p q ≤ 4)
    (want : Wanted (code H a b) (code H p q)) : E p q := by
  let c : Fin 55 := ⟨code H a b,by have := (codeShape H a b).1; omega⟩
  let d : Fin 4 := ⟨code H p q - 1,by omega⟩
  have hd : d.val+1 = code H p q := by dsimp [d]; omega
  have checks := checkDiagrams c d (hd ▸ want)
  let w := witness c d
  obtain ⟨f,hf⟩ := age w.mask
  let l := (samplePair w.left).map f
  let z := (samplePair w.center).map f
  let r := (samplePair w.right).map f
  have left : code H l z = code H a b :=
    (mapCode _ _ f hf _ _).trans checks.1
  have right : code H r z = code H a b :=
    (mapCode _ _ f hf _ _).trans checks.2.1
  have target : code H l r = code H p q :=
    (mapCode _ _ f hf _ _).trans (checks.2.2.trans hd)
  exact transfer hom inv equ target (equ.trans (transfer hom inv equ left.symm ab)
    (equ.symm (transfer hom inv equ right.symm ab)))

theorem canonize [NoMaxOrder X] (H : Edges X) (age : RealizesFive H) (hom : PairHomogeneous H)
    (E : Pair X → Pair X → Prop) (equ : Equivalence E) (inv : Invariant H E) :
    (∀ p q, E p q) ∨ (∀ p q, E p q ↔ p = q) ∨
    (∀ p q, E p q ↔ p.lo = q.lo) ∨ (∀ p q, E p q ↔ p.hi = q.hi) := by
  classical
  let F := ∀ p q : Pair X, p.lo = q.lo → E p q
  let L := ∀ p q : Pair X, p.hi = q.hi → E p q
  have forceF {a b : Pair X} (e : E a b) (nz : a ≠ b) (diff : a.hi ≠ b.hi) : F := by
    intro p q same
    by_cases ne : p = q
    · exact ne ▸ equ.refl _
    have src := codeShape H a b
    have tgt := ((codeShape H p q).2.2.1).mpr ⟨same,ne⟩
    apply bridge age hom inv equ e tgt.1 (by omega)
    unfold Wanted
    have zero : code H a b ≠ 0 := fun h => nz (src.2.1.mp h)
    have nong : ¬(3 ≤ code H a b ∧ code H a b ≤ 4) := fun h => diff ((src.2.2.2.mp h).1)
    exact ⟨zero,fun _ => tgt.2,fun h => (nong h).elim⟩
  have forceL {a b : Pair X} (e : E a b) (nz : a ≠ b) (diff : a.lo ≠ b.lo) : L := by
    intro p q same
    by_cases ne : p = q
    · exact ne ▸ equ.refl _
    have src := codeShape H a b
    have tgt := ((codeShape H p q).2.2.2).mpr ⟨same,ne⟩
    apply bridge age hom inv equ e (by omega) tgt.2
    unfold Wanted
    have zero : code H a b ≠ 0 := fun h => nz (src.2.1.mp h)
    have nong : ¬(1 ≤ code H a b ∧ code H a b ≤ 2) := fun h => diff ((src.2.2.1.mp h).1)
    exact ⟨zero,fun h => by omega,fun _ => tgt.1⟩
  by_cases fs : F
  · by_cases ls : L
    · left
      intro p q
      obtain ⟨z,hz⟩ := exists_gt (max p.hi q.hi)
      let a : Pair X := ⟨p.lo,z,p.valid.trans ((le_max_left _ _).trans_lt hz)⟩
      let b : Pair X := ⟨q.lo,z,q.valid.trans ((le_max_right _ _).trans_lt hz)⟩
      exact equ.trans (fs p a rfl) (equ.trans (ls a b rfl) (fs b q rfl))
    · right; right; left; intro p q
      refine ⟨?_,fs p q⟩
      intro h
      by_contra d
      exact ls (forceL h (fun e => d (congrArg Pair.lo e)) d)
  · by_cases ls : L
    · right; right; right; intro p q
      refine ⟨?_,ls p q⟩
      intro h
      by_contra d
      exact fs (forceF h (fun e => d (congrArg Pair.hi e)) d)
    · right; left; intro p q
      constructor
      · intro h
        by_contra ne
        have le : p.lo = q.lo := by
          by_contra d
          exact ls (forceL h ne d)
        have he : p.hi = q.hi := by
          by_contra d
          exact fs (forceF h ne d)
        cases p; cases q; simp_all
      · rintro rfl
        exact equ.refl _
end
end TripleCanon
end

section
namespace TripleCanon
open Set
variable {X : Type*} [LinearOrder X]

abbrev Aut (H : Edges X) := {f : X ≃o X // ∀ i j k, H (f i) (f j) (f k) = H i j k}
def idAut (H : Edges X) : Aut H := ⟨OrderIso.refl _,fun _ _ _ => rfl⟩

abbrev Atom (X : Type*) := Nat × X

def act {H : Edges X} (g : Nat → Aut H) : Atom X ↪ Atom X where
  toFun p := (p.1,(g p.1).val p.2)
  inj' := by
    rintro ⟨r,x⟩ ⟨s,y⟩ h
    obtain rfl : r = s := congrArg Prod.fst h
    exact Prod.ext rfl ((g r).val.injective (congrArg Prod.snd h))

def Fix {H : Edges X} (S : Finset (Atom X)) (g : Nat → Aut H) :=
  ∀ a ∈ S, act g a = a

def SubsetSupported (H : Edges X) (Y : Set (Atom X)) :=
  ∃ S : Finset (Atom X), ∀ g : Nat → Aut H, Fix S g → ∀ y ∈ Y, act g y ∈ Y

def EqSupported (H : Edges X) (E : Finset (Atom X) → Finset (Atom X) → Prop) :=
  ∃ S : Finset (Atom X), ∀ g : Nat → Aut H, Fix S g → ∀ s t,
    E s t → E (s.map (act g)) (t.map (act g))

def assignOne {H : Edges X} (r : Nat) (f : Aut H) (i : Nat) : Aut H :=
  if i = r then f else idAut H

def slice (S : Finset (Atom X)) (r : Nat) : Finset X :=
  (S.filter (fun z => z.1 = r)).image Prod.snd

theorem memSlice {S : Finset (Atom X)} {r x} : x ∈ slice S r ↔ (r,x) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨i,y⟩,hy,e⟩ := Finset.mem_image.mp h
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hy
    simpa using (show (r,x) = (i,y) from Prod.ext hi.symm e.symm) ▸ hs
  · intro h
    exact Finset.mem_image.mpr ⟨(r,x),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem fixesOne {H : Edges X} {S : Finset (Atom X)} {r : Nat} {f : Aut H}
    (fix : ∀ x ∈ slice S r, f.val x = x) : Fix S (assignOne r f) := by
  rintro ⟨i,x⟩ hx
  by_cases e : i = r
  · subst i
    simpa [act,assignOne] using fix x (memSlice.mpr hx)
  · simp [act,assignOne,e,idAut]

def copyPair (r : Nat) (p : Pair X) : Finset (Atom X) := {(r,p.lo),(r,p.hi)}

theorem mapCopy {H : Edges X} (r : Nat) (f : Aut H) (p : Pair X) :
    (copyPair r p).map (act (assignOne r f)) = copyPair r (p.map f.val.toOrderEmbedding) := by
  simp [copyPair,act,assignOne,Pair.map]

def CanonicalOnRow (E : Finset (Atom X) → Finset (Atom X) → Prop) (r : Nat) :=
  let R := fun p q : Pair X => E (copyPair r p) (copyPair r q)
  (∀ p q, R p q) ∨ (∀ p q, R p q ↔ p = q) ∨
  (∀ p q, R p q ↔ p.lo = q.lo) ∨ (∀ p q, R p q ↔ p.hi = q.hi)

theorem canonicalRow [NoMaxOrder X] (H : Edges X) (age : RealizesFive H)
    (hom : PairHomogeneous H) (E : Finset (Atom X) → Finset (Atom X) → Prop)
    (equ : Equivalence E) (supp : EqSupported H E) : ∃ r, CanonicalOnRow E r := by
  obtain ⟨S,hs⟩ := supp
  obtain ⟨r,hr⟩ := Finset.exists_nat_subset_range (S.image Prod.fst)
  have fresh (x : X) : (r,x) ∉ S := by
    intro h
    have lt := Finset.mem_range.mp (hr (Finset.mem_image.mpr ⟨(r,x),h,rfl⟩))
    exact Nat.lt_irrefl _ lt
  refine ⟨r,canonize H age hom _ ⟨fun _ => equ.refl _,fun h => equ.symm h,fun a b => equ.trans a b⟩ ?_⟩
  intro f pres a b ab
  let g : Aut H := ⟨f,pres⟩
  have fix : Fix S (assignOne r g) := fixesOne (fun x hx => (fresh x (memSlice.mp hx)).elim)
  simpa only [mapCopy] using hs (assignOne r g) fix _ _ ab

/-- This is the induced one-point type over a finite parameter set.
The triple predicate is read on unordered triples (hence symmetric). -/
def SameOne (H : Edges X) (F : Finset X) (x y : X) :=
  (∀ a ∈ F, (a < x ↔ a < y) ∧ (x < a ↔ y < a)) ∧
    (∀ a ∈ F, ∀ b ∈ F, H x a b = H y a b)

def OneHomogeneous (H : Edges X) : Prop := ∀ (F : Finset X) (x y : X), x ∉ F → y ∉ F →
  SameOne H F x y → ∃ f : Aut H, (∀ a ∈ F, f.val a = a) ∧ f.val x = y

/-- The finite-extension property restricted to copies of a single one-point
type: add n ordered vertices in that cut with arbitrary internal edge pattern.
Only the edges involving two old vertices are constrained by the one-point type. -/
def CloneAge (H : Edges X) : Prop := ∀ (F : Finset X) (x : X), x ∉ F → ∀ n (edge : Edges (Fin n)),
  ∃ f : Fin n ↪o X, (∀ i, f i ∉ F ∧ SameOne H F x (f i)) ∧
    ∀ i j k, i < j → j < k → H (f i) (f j) (f k) = edge i j k

def HasTriple (H : Edges X) (s : Finset (Atom X)) :=
  ∃ r a b c, (r,a) ∈ s ∧ (r,b) ∈ s ∧ (r,c) ∈ s ∧ a < b ∧ b < c ∧ H a b c = true

noncomputable def tripleColor (H : Edges X) (s : Finset (Atom X)) : Bool :=
  open Classical in decide (HasTriple H s)

theorem tripleTrue {H : Edges X} {s : Finset (Atom X)} : tripleColor H s = true ↔ HasTriple H s := by
  classical
  simp [tripleColor]

theorem colorInvariant (H : Edges X) (g : Nat → Aut H) (s : Finset (Atom X)) :
    tripleColor H (s.map (act g)) = tripleColor H s := by
  apply Bool.eq_iff_iff.mpr
  rw [tripleTrue,tripleTrue]
  constructor
  · rintro ⟨r,a,b,c,ha,hb,hc,ab,bc,edge⟩
    obtain ⟨⟨ra,x⟩,hx,ex⟩ := Finset.mem_map.mp ha
    obtain ⟨⟨rb,y⟩,hy,ey⟩ := Finset.mem_map.mp hb
    obtain ⟨⟨rc,z⟩,hz,ez⟩ := Finset.mem_map.mp hc
    obtain rfl : ra = r := congrArg Prod.fst ex
    obtain rfl : rb = ra := congrArg Prod.fst ey
    obtain rfl : rc = rb := congrArg Prod.fst ez
    obtain rfl : (g rc).val x = a := congrArg Prod.snd ex
    obtain rfl : (g rc).val y = b := congrArg Prod.snd ey
    obtain rfl : (g rc).val z = c := congrArg Prod.snd ez
    exact ⟨rc,x,y,z,hx,hy,hz,(g rc).val.lt_iff_lt.mp ab,(g rc).val.lt_iff_lt.mp bc,
      (g rc).property x y z ▸ edge⟩
  · rintro ⟨r,a,b,c,ha,hb,hc,ab,bc,edge⟩
    exact ⟨r,(g r).val a,(g r).val b,(g r).val c,Finset.mem_map.mpr ⟨_,ha,rfl⟩,
      Finset.mem_map.mpr ⟨_,hb,rfl⟩,Finset.mem_map.mpr ⟨_,hc,rfl⟩,
      (g r).val.strictMono ab,(g r).val.strictMono bc,((g r).property _ _ _).trans edge⟩

def sampled {n : Nat} (r : Nat) (f : Fin n ↪o X) : Finset (Atom X) :=
  Finset.univ.map ⟨fun i => (r,f i),fun _ _ h => f.injective (congrArg Prod.snd h)⟩

theorem patternOnSubset (H : Edges X) (age : CloneAge H) (hom : OneHomogeneous H)
    (Y : Set (Atom X)) (inf : Y.Infinite) (hs : SubsetSupported H Y) (n : Nat) (hn : 3 ≤ n)
    (color : Bool) : ∃ s : Finset (Atom X), (s : Set (Atom X)) ⊆ Y ∧ s.card = n ∧ tripleColor H s = color := by
  classical
  obtain ⟨S,stable⟩ := hs
  obtain ⟨⟨r,x⟩,hx,out⟩ := (inf.sdiff S.finite_toSet).nonempty
  have fresh : x ∉ slice S r := fun h => out (memSlice.mp h)
  obtain ⟨f,types,pat⟩ := age (slice S r) x fresh n (fun _ _ _ => color)
  have inside (i : Fin n) : (r,f i) ∈ Y := by
    obtain ⟨e,fix,move⟩ := hom _ _ _ fresh (types i).1 (types i).2
    simpa [act,assignOne,move] using stable (assignOne r e) (fixesOne fix) (r,x) hx
  let s := sampled r f
  refine ⟨s,?_,by simp [s,sampled],?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact inside i
  have mem (i : Fin n) : (r,f i) ∈ s := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  cases color with
  | true =>
    apply tripleTrue.mpr
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let k : Fin n := ⟨2,by omega⟩
    have ij : i < j := Nat.zero_lt_one
    have jk : j < k := by change 1 < (2 : Nat); decide
    exact ⟨r,f i,f j,f k,mem i,mem j,mem k,f.strictMono ij,f.strictMono jk,pat i j k ij jk⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨r',a,b,c,ha,hb,hc,ab,bc,edge⟩ := tripleTrue.mp h
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,ej⟩ := Finset.mem_map.mp hb
    obtain ⟨k,_,ek⟩ := Finset.mem_map.mp hc
    obtain rfl : f i = a := congrArg Prod.snd ei
    obtain rfl : f j = b := congrArg Prod.snd ej
    obtain rfl : f k = c := congrArg Prod.snd ek
    rw [pat i j k (f.lt_iff_lt.mp ab) (f.lt_iff_lt.mp bc)] at edge
    contradiction

/-- Every row is an infinite internally linearly ordered subset. The empty
support preserves its membership and its induced order. -/
theorem orderedRows [Infinite X] (H : Edges X) (r : Nat) :
    {a : Atom X | a.1 = r}.Infinite ∧ SubsetSupported H {a : Atom X | a.1 = r} ∧
    ∀ g : Nat → Aut H, ∀ x y : X, (act g (r,x)).2 < (act g (r,y)).2 ↔ x < y := by
  have inf := Set.infinite_range_of_injective (f := fun x : X => (r,x))
    (fun _ _ e => congrArg Prod.snd e)
  exact ⟨inf.mono (by rintro _ ⟨x,rfl⟩; rfl),⟨∅,fun _ _ _ hx => hx⟩,
    fun g _ _ => (g r).val.lt_iff_lt⟩

/-- A single finite-support model has canonical pairs but fails every finite
higher-arity binary Ramsey property on its atom carrier. -/
theorem simultaneousSeparation [NoMaxOrder X] [Infinite X] (H : Edges X)
    (five : RealizesFive H) (pairs : PairHomogeneous H) (age : CloneAge H) (one : OneHomogeneous H) :
    (∀ E, Equivalence E → EqSupported H E → ∃ r, CanonicalOnRow E r ∧
      {a : Atom X | a.1 = r}.Infinite ∧ SubsetSupported H {a : Atom X | a.1 = r} ∧
      ∀ g : Nat → Aut H, ∀ x y : X, (act g (r,x)).2 < (act g (r,y)).2 ↔ x < y) ∧
    (∀ g : Nat → Aut H, ∀ s, tripleColor H (s.map (act g)) = tripleColor H s) ∧
    (∀ n ≥ 3, ∀ Y : Set (Atom X), Y.Infinite → SubsetSupported H Y → ∀ color : Bool,
      ∃ s : Finset (Atom X), (s : Set (Atom X)) ⊆ Y ∧ s.card = n ∧ tripleColor H s = color) := by
  refine ⟨?_,colorInvariant H,fun n hn Y hi hs col => patternOnSubset H age one Y hi hs n hn col⟩
  intro E eq supp
  obtain ⟨r,hr⟩ := canonicalRow H five pairs E eq supp
  exact ⟨r,hr,orderedRows H r⟩

end TripleCanon
end

end CanonicalSeparation
