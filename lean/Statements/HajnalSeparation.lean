module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Order.Filter.Basic

@[expose] public section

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

namespace HajnalProducts

open Classical

theorem Supports.move {S T : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    {x : X} (hs : Supports (S := S) T x) (g : stab S) :
    Supports (S := S) (T.image g.val) (g • x) := by
  intro v hv
  have hh := hs (g⁻¹*v*g) fun a ha => by
    change g.val.symm (v.val (g.val a)) = a
    rw [hv _ (Finset.mem_image_of_mem _ ha),Equiv.symm_apply_apply]
  simpa [mul_smul] using congrArg (g • ·) hh

theorem Placement.transport {S : Finset ℕ} {X : Type*} [MulAction (stab S) X]
    (f : Placement S) (nom : Nominal S X) (v g : stab S)
    (hv : ∀ a, v.val (f.place a) = f.place (g.val a)) (x : X) :
    v • f.rename nom x = f.rename nom (g • x) := by
  obtain ⟨T,hs⟩ := nom x
  obtain ⟨l,hl⟩ := f.realize T
  obtain ⟨r,hr⟩ := f.realize (T.image g.val)
  rw [f.rename_eq nom hs l hl,f.rename_eq nom (hs.move g) r hr,← mul_smul,← mul_smul]
  apply agree_on_support hs
  intro a ha
  change v.val (l.val a) = r.val (g.val a)
  rw [hl a ha,hv,hr _ (Finset.mem_image_of_mem _ ha)]

/-- Two infinite reservoirs intersect precisely on the finite parameter set. -/
def reservoir (S : Finset ℕ) (i : Fin 2) : Placement S where
  place a := if a ∈ S then a else S.sup id + 1 + 2*a + i.val
  inj := by
    intro a b h
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha,hb,ite_true,ite_false] at h
    · exact h
    · have bound : a ≤ S.sup id := Finset.le_sup (f := id) ha
      omega
    · have bound : b ≤ S.sup id := Finset.le_sup (f := id) hb
      omega
    · omega
  fixed := fun a ha => by simp [ha]

theorem reservoir_disjoint {S : Finset ℕ} {i j : Fin 2} (ij : i ≠ j)
    {a b : ℕ} (h : (reservoir S i).place a = (reservoir S j).place b) :
    a ∈ S ∧ a = b := by
  change (if a ∈ S then a else S.sup id + 1 + 2*a + i.val) =
    (if b ∈ S then b else S.sup id + 1 + 2*b + j.val) at h
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha,hb,ite_true,ite_false] at h
  · exact ⟨ha,h⟩
  · have bound : a ≤ S.sup id := Finset.le_sup (f := id) ha
    omega
  · have bound : b ≤ S.sup id := Finset.le_sup (f := id) hb
    omega
  · have ne : i.val ≠ j.val := fun e => ij (Fin.ext e)
    omega

noncomputable def Placement.localPerm {S : Finset ℕ} (f : Placement S) (g : stab S) : Equiv.Perm ℕ :=
  g.val.extendDomain (Equiv.ofInjective f.place f.inj)

theorem Placement.local_on {S : Finset ℕ} (f : Placement S) (g : stab S) (a : ℕ) :
    f.localPerm g (f.place a) = f.place (g.val a) :=
  Equiv.Perm.extendDomain_apply_image g.val (Equiv.ofInjective f.place f.inj) a

noncomputable def Placement.localAction {S : Finset ℕ} (f : Placement S) (g : stab S) : stab S :=
  ⟨f.localPerm g,fun a ha => by
    calc f.localPerm g a = f.localPerm g (f.place a) := congrArg _ (f.fixed a ha).symm
         _ = f.place (g.val a) := f.local_on g a
         _ = a := by rw [g.property a ha,f.fixed a ha]⟩

theorem reservoir_other {S : Finset ℕ} {i j : Fin 2} (ij : i ≠ j) (g : stab S) (b : ℕ) :
    ((reservoir S i).localAction g).val ((reservoir S j).place b) = (reservoir S j).place b := by
  let f := reservoir S i
  let t := (reservoir S j).place b
  change f.localPerm g t = t
  by_cases ht : t ∈ Set.range f.place
  · obtain ⟨a,ea⟩ := ht
    have hs : a ∈ S := (reservoir_disjoint ij ea).1
    rw [← ea,f.local_on,g.property a hs]
  · exact Equiv.Perm.extendDomain_apply_not_subtype g.val (Equiv.ofInjective f.place f.inj) ht

end HajnalProducts

end

section

namespace HajnalProducts

open Set Filter

/-- Proper named colors for a binary adjacency relation, which may have loops
when formed by taking vertex orbits. -/
def Proper {V C : Type*} (R : V → V → Prop) (c : V → C) : Prop :=
  ∀ ⦃x y⦄, R x y → c x ≠ c y

def finiteOn {V : Type*} (R : V → V → Prop) (s : Set V) : Prop :=
  ∃ (bound : ℕ) (c : V → ℕ), (∀ x, c x < bound) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → R x y → c x ≠ c y

theorem finiteOn_mono {V : Type*} {R : V → V → Prop} {s t : Set V}
    (h : finiteOn R t) (inc : s ⊆ t) : finiteOn R s := by
  obtain ⟨n,c,hn,hc⟩ := h
  exact ⟨n,c,hn,fun _ hx _ hy => hc (inc hx) (inc hy)⟩

theorem finiteOn_union {V : Type*} {R : V → V → Prop} {s t : Set V}
    (a : finiteOn R s) (b : finiteOn R t) : finiteOn R (s ∪ t) := by
  classical
  obtain ⟨m,c,hm,hc⟩ := a
  obtain ⟨n,d,hn,hd⟩ := b
  refine ⟨m+n,fun x => if x ∈ s then c x else m+d x,fun x => ?_, ?_⟩
  · dsimp only
    split <;> have := hm x <;> have := hn x <;> omega
  · intro x hx y hy hxy
    by_cases xs : x ∈ s <;> by_cases ys : y ∈ s <;> simp only [xs,ys,ite_true,ite_false]
    · exact hc xs ys hxy
    · have := hm x
      omega
    · have := hm y
      omega
    · have := hd (hx.resolve_left xs) (hy.resolve_left ys) hxy
      omega

/-- The dual of the ideal of finitely colorable induced subrelations. -/
def colorFilter {V : Type*} (R : V → V → Prop) : Filter V where
  sets := {s | finiteOn R sᶜ}
  univ_sets := by
    exact ⟨1,fun _ => 0,fun _ => Nat.zero_lt_one,fun _ hx => False.elim (hx trivial)⟩
  sets_of_superset := fun ht h => finiteOn_mono ht (compl_subset_compl.mpr h)
  inter_sets := fun ht hu => by
    change finiteOn R (_ ∩ _)ᶜ
    rw [compl_inter]
    exact finiteOn_union ht hu

theorem edge_ultrafilter {V : Type*} (R : V → V → Prop) (inf : ¬finiteOn R univ) :
    ∃ U : Ultrafilter V, ∀ s ∈ U, ∃ x ∈ s, ∃ y ∈ s, R x y := by
  classical
  have : (colorFilter R).NeBot := by
    rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
    change ¬finiteOn R (∅ : Set V)ᶜ
    simpa using inf
  obtain ⟨U,le⟩ := Ultrafilter.exists_le (colorFilter R)
  refine ⟨U,fun s hs => ?_⟩
  by_contra hn
  have small : finiteOn R s := by
    exact ⟨1,fun _ => 0,fun _ => Nat.zero_lt_one,
      fun x hx y hy e => False.elim (hn ⟨x,hx,y,hy,e⟩)⟩
  have hc : sᶜ ∈ colorFilter R := by
    change finiteOn R sᶜᶜ
    simpa using small
  exact (U.compl_notMem hs) (le hc)

/-- Hajnal's ground-universe color bound, valid even for looped orbit graphs.
A named finite coloring of the product gives one of the first factor when
the second has no finite coloring. -/
theorem ground_product {X Y C : Type*} [Finite C] (G : X → X → Prop) (H : Y → Y → Prop)
    (inf : ¬finiteOn H univ) (c : X × Y → C)
    (hc : Proper (fun p q : X × Y => G p.1 q.1 ∧ H p.2 q.2) c) :
    ∃ d : X → C, Proper G d := by
  obtain ⟨U,edge⟩ := edge_ultrafilter H inf
  have selected (x : X) : ∃ i, ∀ᶠ y in U, c (x,y) = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_,rfl⟩)
  let d x := (selected x).choose
  refine ⟨d,fun {x x'} adj eq => ?_⟩
  have a : ∀ᶠ y in U, c (x,y) = d x := (selected x).choose_spec
  have b : ∀ᶠ y in U, c (x',y) = d x' := (selected x').choose_spec
  obtain ⟨y,hy,y',hy',ey⟩ := edge _ (a.and b)
  exact hc (x := (x,y)) (y := (x',y')) ⟨adj,ey⟩ (hy.1.trans (eq.trans hy'.2.symm))

end HajnalProducts

end

section

namespace HajnalProducts

variable {S : Finset ℕ} {X Y C : Type*} [MulAction (stab S) X] [MulAction (stab S) Y]

def Invariant (S : Finset ℕ) {V : Type*} [MulAction (stab S) V] (G : V → V → Prop) : Prop :=
  ∀ g : stab S, ∀ ⦃x y⦄, G x y → G (g • x) (g • y)

abbrev Orbit (S : Finset ℕ) (X : Type*) [MulAction (stab S) X] :=
  Quotient (MulAction.orbitRel (stab S) X)

def orbitOf (S : Finset ℕ) {X : Type*} [MulAction (stab S) X] (x : X) : Orbit S X :=
  Quotient.mk _ x

theorem orbitOf_smul (g : stab S) (x : X) : orbitOf S (g • x) = orbitOf S x :=
  Quotient.sound ⟨g,rfl⟩

theorem orbit_move {x : X} {p : Orbit S X} (hp : orbitOf S x = p) :
    ∃ g : stab S, g • p.out = x := by
  exact Quotient.exact (hp.trans (Quotient.out_eq p).symm)

def orbitGraph (S : Finset ℕ) {X : Type*} [MulAction (stab S) X] (G : X → X → Prop)
    (p q : Orbit S X) : Prop := ∃ x y, orbitOf S x = p ∧ orbitOf S y = q ∧ G x y

noncomputable def independentColor (nx : Nominal S X) (ny : Nominal S Y) (c : X × Y → C)
    (x : X) (y : Y) : C :=
  c ((reservoir S 0).rename nx x,(reservoir S 1).rename ny y)

theorem independent_left (nx : Nominal S X) (ny : Nominal S Y) (c : X × Y → C)
    (inv : ∀ (g : stab S) x y, c (g • x,g • y) = c (x,y)) (g : stab S) (x : X) (y : Y) :
    independentColor nx ny c (g • x) y = independentColor nx ny c x y := by
  let v := (reservoir S 0).localAction g
  have left := (reservoir S 0).transport nx v g ((reservoir S 0).local_on g) x
  have right := (reservoir S 1).transport ny v 1 (fun a => reservoir_other (by decide : (0 : Fin 2) ≠ 1) g a) y
  simp only [one_smul] at right
  unfold independentColor
  calc c ((reservoir S 0).rename nx (g • x),(reservoir S 1).rename ny y) =
        c (v • (reservoir S 0).rename nx x,v • (reservoir S 1).rename ny y) := by rw [left,right]
       _ = _ := inv _ _ _

theorem independent_right (nx : Nominal S X) (ny : Nominal S Y) (c : X × Y → C)
    (inv : ∀ (g : stab S) x y, c (g • x,g • y) = c (x,y)) (g : stab S) (x : X) (y : Y) :
    independentColor nx ny c x (g • y) = independentColor nx ny c x y := by
  let v := (reservoir S 1).localAction g
  have left := (reservoir S 0).transport nx v 1 (fun a => reservoir_other (by decide : (1 : Fin 2) ≠ 0) g a) x
  have right := (reservoir S 1).transport ny v g ((reservoir S 1).local_on g) y
  simp only [one_smul] at left
  unfold independentColor
  calc c ((reservoir S 0).rename nx x,(reservoir S 1).rename ny (g • y)) =
        c (v • (reservoir S 0).rename nx x,v • (reservoir S 1).rename ny y) := by rw [left,right]
       _ = _ := inv _ _ _

/-- Independent placement descends every supported homomorphism to the
product of the two possibly looped orbit graphs, with its original codomain. -/
theorem orbit_product {G : X → X → Prop} {H : Y → Y → Prop} (K : C → C → Prop)
    (nx : Nominal S X) (ny : Nominal S Y) (gx : Invariant S G) (gy : Invariant S H) :
    (∃ c : X × Y → C, (∀ (g : stab S) x y, c (g • x,g • y) = c (x,y)) ∧
      ∀ ⦃x x' : X⦄ ⦃y y' : Y⦄, G x x' → H y y' → K (c (x,y)) (c (x',y'))) ↔
    ∃ d : Orbit S X × Orbit S Y → C,
      ∀ ⦃p p'⦄ ⦃q q'⦄, orbitGraph S G p p' → orbitGraph S H q q' → K (d (p,q)) (d (p',q')) := by
  constructor
  · rintro ⟨c,inv,hc⟩
    let d (z : Orbit S X × Orbit S Y) := independentColor nx ny c z.1.out z.2.out
    refine ⟨d,fun {p p' q q'} hp hq => ?_⟩
    obtain ⟨x,x',px,px',ex⟩ := hp
    obtain ⟨y,y',qy,qy',ey⟩ := hq
    have read {a : X} {b : Y} {r : Orbit S X} {t : Orbit S Y}
        (ar : orbitOf S a = r) (bt : orbitOf S b = t) : d (r,t) = independentColor nx ny c a b := by
      obtain ⟨g,eg⟩ := orbit_move ar
      obtain ⟨h,eh⟩ := orbit_move bt
      rw [← eg,← eh,independent_left nx ny c inv,independent_right nx ny c inv]
    rw [read px qy,read px' qy']
    obtain ⟨l,la,lb⟩ := (reservoir S 0).joint nx x x'
    obtain ⟨r,ra,rb⟩ := (reservoir S 1).joint ny y y'
    unfold independentColor
    rw [la,lb,ra,rb]
    exact hc (gx l ex) (gy r ey)
  · rintro ⟨d,hd⟩
    refine ⟨fun z => d (orbitOf S z.1,orbitOf S z.2),fun g x y => ?_,fun {x x' y y'} ex ey => ?_⟩
    · simp only [orbitOf_smul]
    · exact hd ⟨x,x',rfl,rfl,ex⟩ ⟨y,y',rfl,rfl,ey⟩

end HajnalProducts

end

section

namespace HajnalProducts

variable {S : Finset ℕ} {X Y : Type*} [MulAction (stab S) X] [MulAction (stab S) Y]

/-- A proper coloring into a named palette in the ground universe with S
as support. The group acts trivially on the palette. -/
def Named (S : Finset ℕ) {V : Type*} [MulAction (stab S) V] (G : V → V → Prop)
    (C : Type*) : Prop := ∃ c : V → C, (∀ (g : stab S) x, c (g • x) = c x) ∧ Proper G c

/-- Hajnal's finite-color equivalence, for arbitrary supported vertex
carriers and invariant simple graphs under the full finite-support atom action. -/
theorem finite_product (nx : Nominal S X) (ny : Nominal S Y)
    (G : SimpleGraph X) (H : SimpleGraph Y) (gx : Invariant S G.Adj) (hy : Invariant S H.Adj)
    (inf : ∀ n : ℕ, ¬ Named S H.Adj (Fin n)) (k : ℕ) :
    (∃ c : X × Y → Fin k, (∀ (g : stab S) x y, c (g • x,g • y) = c (x,y)) ∧
      Proper (fun p q : X × Y => G.Adj p.1 q.1 ∧ H.Adj p.2 q.2) c) ↔ Named S G.Adj (Fin k) := by
  constructor
  · rintro ⟨c,ic,pc⟩
    obtain ⟨d,pd⟩ := (orbit_product (fun a b : Fin k => a ≠ b) nx ny gx hy).mp
      ⟨c,ic,fun {x x' y y'} e h => pc (x := (x,y)) (y := (x',y')) ⟨e,h⟩⟩
    have unbounded : ¬ finiteOn (orbitGraph S H.Adj) Set.univ := by
      rintro ⟨n,w,bound,proper⟩
      apply inf n
      refine ⟨fun y => ⟨w (orbitOf S y),bound _⟩,fun g y => ?_,fun {y z} h => ?_⟩
      · apply Fin.ext
        exact congrArg w (orbitOf_smul g y)
      · intro eq
        exact proper (Set.mem_univ _) (Set.mem_univ _) ⟨y,z,rfl,rfl,h⟩ (congrArg Fin.val eq)
    obtain ⟨u,hu⟩ := ground_product (orbitGraph S G.Adj) (orbitGraph S H.Adj) unbounded d
      (fun {p q} e => pd e.1 e.2)
    exact ⟨fun x => u (orbitOf S x),fun g x => congrArg u (orbitOf_smul g x),
      fun {x y} e => hu (x := orbitOf S x) (y := orbitOf S y) ⟨x,y,rfl,rfl,e⟩⟩
  · rintro ⟨c,ic,pc⟩
    exact ⟨fun z => c z.1,fun g x _ => ic g x,fun {p q} e => pc e.1⟩

/-- Even the family of all unordered pairs of atoms has no finitely
supported choice function. It suffices to require invariance on each
setwise fixed pair. -/
theorem no_pair_selector (S : Finset ℕ) :
    ¬ ∃ f : (p : Finset ℕ) → p.card = 2 → ℕ,
      (∀ p hp, f p hp ∈ p) ∧ ∀ p hp (g : stab S), p.image g.val = p → g.val (f p hp) = f p hp := by
  rintro ⟨f,picks,stable⟩
  let a := S.sup id + 1
  let b := a + 1
  have ne : a ≠ b := Nat.ne_of_lt (Nat.lt_succ_self a)
  have hp : ({a,b} : Finset ℕ).card = 2 := by simp [ne]
  let g : stab S := ⟨Equiv.swap a b,fun z hz => by
    have hz' : z ≤ S.sup id := Finset.le_sup (f := id) hz
    exact Equiv.swap_apply_of_ne_of_ne (by dsimp [a]; omega) (by dsimp [a,b]; omega)⟩
  have moved := stable _ hp g (by
    change ({a,b} : Finset ℕ).image (Equiv.swap a b) = _
    simp [Finset.pair_comm])
  have mem := picks _ hp
  rcases Finset.mem_insert.mp mem with left | right
  · change Equiv.swap a b _ = _ at moved
    rw [left,Equiv.swap_apply_left] at moved
    exact ne moved.symm
  · have last := Finset.mem_singleton.mp right
    change Equiv.swap a b _ = _ at moved
    rw [last,Equiv.swap_apply_right] at moved
    exact ne moved

end HajnalProducts

end

section

namespace HajnalPairs
open SimpleGraph Set
open scoped Classical
universe u

/-- Choice on the single family of all unordered pairs. It covers every
indexed family of pairs by applying the same selector to the value of each query. -/
def ChoicePairs : Prop := ∀ (A : Type u),
  ∃ s : (p : Finset A) → p.card = 2 → A, ∀ p h, s p h ∈ p

def side {V : Type*} (G : SimpleGraph V) (x : V) (t : ℕ) : Set V :=
  {y | ∃ w : G.Walk x y, w.length % 2 = t}

theorem flip_side {V : Type*} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    side G x 0 = side G y 1 := by
  ext z
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.cons h.symm,by rw [Walk.length_cons]; omega⟩
  · rintro ⟨w,hw⟩
    exact ⟨w.cons h,by rw [Walk.length_cons]; omega⟩

theorem color_with_pairs {V : Type u} (P : ChoicePairs.{u}) (G : SimpleGraph V)
    (even : ∀ x, ∀ w : G.Walk x x, Even w.length) : G.Colorable 2 := by
  classical
  obtain ⟨s,pick⟩ := P (Set V)
  let E (x : V) := side G x 0
  let O (x : V) := side G x 1
  have diff (x : V) : E x ≠ O x := by
    intro he
    have zero : x ∈ E x := ⟨.nil,rfl⟩
    obtain ⟨w,hw⟩ := (he ▸ zero : x ∈ O x)
    have := Nat.even_iff.mp (even x w)
    omega
  let pair (x : V) : Finset (Set V) := {E x,O x}
  have card (x : V) : (pair x).card = 2 := by simp [pair,diff]
  let chosen (x : V) := s (pair x) (card x)
  let c (x : V) : Fin 2 := if chosen x = E x then 0 else 1
  refine ⟨Coloring.mk c ?_⟩
  intro x y adj
  have e₁ : E x = O y := flip_side adj
  have e₂ : O x = E y := (flip_side adj.symm).symm
  have same : pair x = pair y := by simp [pair,e₁,e₂,Finset.pair_comm]
  have same' : chosen x = chosen y := by
    exact congrArg (fun p : {z : Finset (Set V) // z.card = 2} => s p.1 p.2)
      (show (⟨pair x,card x⟩ : {z : Finset (Set V) // z.card = 2}) = ⟨pair y,card y⟩ from Subtype.ext same)
  have mem := pick (pair x) (card x)
  change chosen x ∈ ({E x,O x} : Finset (Set V)) at mem
  rw [Finset.mem_insert,Finset.mem_singleton] at mem
  have nexy : E x ≠ E y := fun e => diff x (e.trans e₂.symm)
  rcases mem with a | b
  · have a' : chosen y ≠ E y := fun e => nexy (a.symm.trans (same'.trans e))
    simp [c,a,a']
  · have xno : chosen x ≠ E x := fun e => diff x (e.symm.trans b)
    have yyes : chosen y = E y := same'.symm.trans (b.trans e₂)
    simp [c,xno,yyes]

def product {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

def repeatLoop {V : Type*} {G : SimpleGraph V} {x : V} (w : G.Walk x x) :
    (n : ℕ) → G.Walk x x
  | 0 => .nil
  | n+1 => (repeatLoop w n).append w

theorem repeat_length {V : Type*} {G : SimpleGraph V} {x : V} (w : G.Walk x x) (n : ℕ) :
    (repeatLoop w n).length = n*w.length := by
  induction n with
  | zero => simp [repeatLoop]
  | succ n ih => simp [repeatLoop,ih,Nat.succ_mul]

def sequenceWalk {V : Type*} (G : SimpleGraph V) (f : ℕ → V) :
    (n : ℕ) → (∀ i < n, G.Adj (f i) (f (i+1))) → G.Walk (f 0) (f n)
  | 0, _ => .nil
  | n+1, h => (sequenceWalk G f n (fun i hi => h i (by omega))).concat (h n (by omega))

theorem sequence_length {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (n : ℕ)
    (h : ∀ i < n, G.Adj (f i) (f (i+1))) : (sequenceWalk G f n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sequenceWalk,ih]

theorem synchronize {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y}
    (u : G.Walk x x) (v : H.Walk y y) (hu : Odd u.length) (hv : Odd v.length) :
    ¬ (product G H).Colorable 2 := by
  intro colored
  let U := repeatLoop u v.length
  let V' := repeatLoop v u.length
  have same : U.length = V'.length := by simp [U,V',repeat_length,Nat.mul_comm]
  let f (i : ℕ) := (U.getVert i,V'.getVert i)
  have edges (i : ℕ) (hi : i < U.length) : (product G H).Adj (f i) (f (i+1)) :=
    ⟨U.adj_getVert_succ hi,V'.adj_getVert_succ (same ▸ hi)⟩
  have ends : f U.length = f 0 := by
    dsimp [f]; rw [Walk.getVert_length,same,Walk.getVert_length]; simp
  let w := sequenceWalk (product G H) f U.length edges
  have len := sequence_length (product G H) f U.length edges
  change w.length = U.length at len
  have even := two_colorable_iff_forall_loop_even.mp colored _ (w.copy rfl ends)
  rw [Walk.length_copy] at even
  have odd : Odd U.length := by simpa [U,repeat_length] using hv.mul hu
  exact (Nat.not_even_iff_odd.mpr odd) (len ▸ even)

/-- Answer to Banerjee's Question 6.2. Under choice for pairs, two
non-bipartite graphs have a non-bipartite categorical product. -/
theorem nonbipartite_product {V W : Type u} (P : ChoicePairs.{u})
    {G : SimpleGraph V} {H : SimpleGraph W} (g : ¬ G.Colorable 2) (h : ¬ H.Colorable 2) :
    ¬ (product G H).Colorable 2 := by
  classical
  have loop {A : Type u} (K : SimpleGraph A) (bad : ¬ K.Colorable 2) :
      ∃ x, ∃ w : K.Walk x x, Odd w.length := by
    by_contra! hn
    exact bad (color_with_pairs P K (fun x w => Nat.not_odd_iff_even.mp (hn x w)))
  obtain ⟨x,u,hu⟩ := loop G g
  obtain ⟨y,v,hv⟩ := loop H h
  exact synchronize u v hu hv

theorem P_three {V W : Type u} (P : ChoicePairs.{u}) (G : SimpleGraph V) (H : SimpleGraph W)
    (three : G.Colorable 3) (minimal : ¬ G.Colorable 2) (inf : ∀ n, ¬ H.Colorable n) :
    (product G H).Colorable 3 ∧ ¬ (product G H).Colorable 2 := by
  obtain ⟨c⟩ := three
  exact ⟨⟨Coloring.mk (fun x => c x.1) (fun h => c.valid h.1)⟩,nonbipartite_product P minimal (inf 2)⟩

end HajnalPairs

end

section

namespace HajnalProducts

def SupportedColor (S : Finset ℕ) {X : Type*} [MulAction (stab S) X]
    (R : X → X → Prop) (n : ℕ) : Prop :=
  ∃ (T : Finset ℕ) (c : X → Fin n), Proper R c ∧
    ∀ g : stab S, (∀ z ∈ T, g.val z = z) → ∀ x, c (g • x) = c x

def restrictStab {S U : Finset ℕ} (h : S ⊆ U) : stab U →* stab S :=
  Subgroup.inclusion (fun _ g z hz => g z (h hz))

def extendStab {S T : Finset ℕ} (g : stab S) (fix : ∀ z ∈ T, g.val z = z) : stab (S ∪ T) :=
  ⟨g.val,fun z hz => (Finset.mem_union.mp hz).elim (g.property z) (fix z)⟩

theorem restrict_nominal {S U : Finset ℕ} (h : S ⊆ U) {X : Type*}
    [MulAction (stab S) X] (nom : Nominal S X) :
    letI := MulAction.compHom X (restrictStab h)
    Nominal U X := by
  letI := MulAction.compHom X (restrictStab h)
  intro x
  obtain ⟨T,ht⟩ := nom x
  exact ⟨T,fun g fix => ht (restrictStab h g) fix⟩

/-- All quantified colorings carry some finite support, which can vary
independently of the support common to the graph parameters. -/
theorem internal_product {S : Finset ℕ} {X Y : Type*} [MulAction (stab S) X] [MulAction (stab S) Y]
    (nx : Nominal S X) (ny : Nominal S Y) (G : SimpleGraph X) (H : SimpleGraph Y)
    (gx : Invariant S G.Adj) (hy : Invariant S H.Adj)
    (unbounded : ∀ n, ¬ SupportedColor S H.Adj n) (k : ℕ) :
    SupportedColor S (fun p q : X × Y => G.Adj p.1 q.1 ∧ H.Adj p.2 q.2) k ↔
      SupportedColor S G.Adj k := by
  constructor
  · rintro ⟨T,c,proper,ic⟩
    let U := S ∪ T
    have su : S ⊆ U := Finset.subset_union_left
    let inc := restrictStab su
    letI := MulAction.compHom X inc
    letI := MulAction.compHom Y inc
    have no (n : ℕ) : ¬ Named U H.Adj (Fin n) := by
      rintro ⟨d,id',pd⟩
      exact unbounded n ⟨T,d,pd,fun g hg y => id' (extendStab g hg) y⟩
    obtain ⟨d,stable,pd⟩ := (finite_product (restrict_nominal su nx) (restrict_nominal su ny) G H
      (fun g => gx (inc g)) (fun g => hy (inc g)) no k).1
      ⟨c,fun g x y => ic (inc g) (fun z hz => g.property z (Finset.mem_union_right S hz)) (x,y),proper⟩
    exact ⟨T,d,pd,fun g fix x => stable (extendStab g fix) x⟩
  · rintro ⟨T,c,proper,ic⟩
    exact ⟨T,fun p => c p.1,fun {x y} e => proper e.1,fun g fix p => ic g fix p.1⟩

end HajnalProducts

end

section

namespace HajnalProducts
open Set Filter

/-- Ground elements of this carrier are finite lists of atoms. Each list has
finite support, namely its set of entries. -/
abbrev Sample := List ℕ

def admissible (P : Set Sample) : Prop :=
  ∃ T : Finset ℕ, ∀ g : stab T, ∀ l : Sample, l.map g.val ∈ P ↔ l ∈ P

theorem adm_inter {A B : Set Sample} (a : admissible A) (b : admissible B) : admissible (A ∩ B) := by
  obtain ⟨S,hS⟩ := a; obtain ⟨T,hT⟩ := b
  refine ⟨S ∪ T,fun g l => ?_⟩
  exact and_congr (hS ⟨g.val,fun z hz => g.property z (Finset.mem_union_left T hz)⟩ l)
    (hT ⟨g.val,fun z hz => g.property z (Finset.mem_union_right S hz)⟩ l)

theorem adm_compl {A : Set Sample} (a : admissible A) : admissible Aᶜ := by
  obtain ⟨S,hS⟩ := a
  exact ⟨S,fun g l => not_congr (hS g l)⟩

def cone (S : Finset ℕ) : Set Sample := {l | ∀ a ∈ S, a ∈ l}

theorem cone_univ : ∃ S : Finset ℕ, cone S ⊆ (univ : Set Sample) :=
  ⟨∅,subset_univ _⟩

theorem cone_upward {A B : Set Sample} (small : ∃ S, cone S ⊆ A) (le : A ⊆ B) :
    ∃ S, cone S ⊆ B := by
  obtain ⟨S,h⟩ := small
  exact ⟨S,h.trans le⟩

theorem cone_inter {A B : Set Sample} (a : ∃ S, cone S ⊆ A) (b : ∃ T, cone T ⊆ B) :
    ∃ U, cone U ⊆ A ∩ B := by
  obtain ⟨S,hS⟩ := a
  obtain ⟨T,hT⟩ := b
  exact ⟨S ∪ T,fun l h => ⟨hS (fun z hz => h z (Finset.mem_union_left T hz)),
    hT (fun z hz => h z (Finset.mem_union_right S hz))⟩⟩

def coneFilter : Filter Sample where
  sets := {A | ∃ S, cone S ⊆ A}
  univ_sets := cone_univ
  sets_of_superset := @cone_upward
  inter_sets := @cone_inter

theorem cone_pull {A : Set Sample} (g : Equiv.Perm ℕ) (h : A ∈ coneFilter) :
    ((fun l : Sample => l.map g) ⁻¹' A) ∈ coneFilter := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T.image g.symm,fun l hl => hT (fun z hz => ?_)⟩
  exact List.mem_map.mpr ⟨g.symm z,hl _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),g.apply_symm_apply z⟩

theorem cone_invariant (g : Equiv.Perm ℕ) (A : Set Sample) :
    ((fun l : Sample => l.map g) ⁻¹' A) ∈ coneFilter ↔ A ∈ coneFilter := by
  refine ⟨fun h => ?_,cone_pull g⟩
  have inv := cone_pull g.symm h
  have eq : ((fun l : Sample => l.map g.symm) ⁻¹' ((fun l : Sample => l.map g) ⁻¹' A)) = A := by
    ext l
    change (l.map g.symm).map g ∈ A ↔ l ∈ A
    simp [List.map_map]
  exact eq ▸ inv

theorem cone_proper : coneFilter.NeBot := by
  refine ⟨fun eq => ?_⟩
  have small : (∅ : Set Sample) ∈ coneFilter := eq ▸ Filter.mem_bot
  obtain ⟨T,h⟩ := small
  exact h (show T.toList ∈ cone T from fun z hz => Finset.mem_toList.mpr hz)

theorem cone_admissible (S : Finset ℕ) : admissible (cone S) := by
  refine ⟨S,fun g l => ?_⟩
  constructor
  · intro h a ha
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (h a ha)
    exact g.val.injective (eq.trans (g.property a ha).symm) ▸ hb
  · intro h a ha
    exact List.mem_map.mpr ⟨a,h a ha,g.property a ha⟩

def before (x y : ℕ) : Sample → Bool
  | [] => false
  | a::l => if a=x then true else if a=y then false else before x y l

theorem before_map (g : Equiv.Perm ℕ) (x y : ℕ) (l : Sample) :
    before (g x) (g y) (l.map g) = before x y l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [before,Equiv.apply_eq_iff_eq,ih]

theorem opposite {x y : ℕ} (xy : x ≠ y) (l : Sample) (mem : x ∈ l) :
    before x y l ≠ before y x l := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    by_cases ax : a=x
    · subst a; simp [before,xy]
    by_cases ay : a=y
    · subst a; simp [before,xy.symm]
    · simpa [before,ax,ay] using ih ((List.mem_cons.mp mem).resolve_left (fun e => ax e.symm))

def preference (x y : ℕ) : Set Sample := {l | before x y l = true}

theorem preference_admissible (x y : ℕ) : admissible (preference x y) := by
  refine ⟨{x,y},fun g l => ?_⟩
  have eq := before_map g.val x y l
  rw [g.property x (by simp),g.property y (by simp)] at eq
  exact eq_iff_eq_cancel_right.mpr eq

/-- An internal ultrafilter need only act on admissible subsets of the
carrier. Its values on other predicates are unrestricted. -/
def supportedExtension (F : Filter Sample) : Prop :=
  ∃ (T : Finset ℕ) (U : Set Sample → Prop),
    (∀ A, admissible A → A ∈ F → U A) ∧
    (∀ A, admissible A → U A ∨ U Aᶜ) ∧
    (∀ A B, admissible A → admissible B → U A → U B → U (A ∩ B)) ∧
    (∀ A, admissible A → U A → A.Nonempty) ∧
    (∀ g : stab T, ∀ A, admissible A → (U ((fun l : Sample => l.map g.val) ⁻¹' A) ↔ U A))

theorem no_supported_extension : ¬ supportedExtension coneFilter := by
  rintro ⟨T,U,extendsU,decideU,inter,proper,stable⟩
  let x := T.sup id + 1
  let y := x + 1
  have xy : x ≠ y := Nat.ne_of_lt (Nat.lt_succ_self x)
  let g : stab T := ⟨Equiv.swap x y,fun a ha => by
    have bound : a ≤ T.sup id := Finset.le_sup (f := id) ha
    exact Equiv.swap_apply_of_ne_of_ne (by dsimp [x]; omega) (by dsimp [x,y]; omega)⟩
  let A := preference x y
  let B := preference y x
  have a := preference_admissible x y
  have b := preference_admissible y x
  have rev : (fun l : Sample => l.map g.val) ⁻¹' A = B := by
    ext l
    change before x y (l.map (Equiv.swap x y)) = true ↔ before y x l = true
    have h := before_map (Equiv.swap x y) y x l
    simpa using congrArg (· = true) h |> Iff.of_eq
  have eq : U B ↔ U A := rev ▸ stable g A a
  let C := cone {x}
  have c := cone_admissible {x}
  have uc : U C := extendsU C c ⟨{x},Subset.rfl⟩
  have exists3 {P Q : Set Sample} (p : admissible P) (q : admissible Q) (up : U P) (uq : U Q) :
      ∃ l ∈ C, l ∈ P ∧ l ∈ Q := by
    obtain ⟨l,hl,rest⟩ := proper _ (adm_inter c (adm_inter p q)) (inter _ _ c (adm_inter p q)
      uc (inter _ _ p q up uq))
    exact ⟨l,hl,rest⟩
  by_cases ua : U A
  · obtain ⟨l,hc,p,q⟩ := exists3 a b ua (eq.mpr ua)
    exact opposite xy l (hc x (by simp)) (p.trans q.symm)
  · obtain ⟨l,hc,p,q⟩ := exists3 (adm_compl a) (adm_compl b)
      ((decideU A a).resolve_left ua) ((decideU B b).resolve_left (fun e => ua (eq.mp e)))
    exact opposite xy l (hc x (by simp)) ((Bool.eq_false_iff.mpr p).trans (Bool.eq_false_iff.mpr q).symm)

end HajnalProducts

end

section

namespace HajnalProducts

/-- In the finite-support interpretation, one invariant proper filter with
a basis of admissible cylinders has no internally supported extension
deciding all admissible subsets. -/
theorem filter_counterexample :
    coneFilter.NeBot ∧ (∀ g : Equiv.Perm ℕ, ∀ A : Set Sample,
      ((fun l : Sample => l.map g) ⁻¹' A) ∈ coneFilter ↔ A ∈ coneFilter) ∧
      (∀ A ∈ coneFilter, ∃ T : Finset ℕ, admissible (cone T) ∧ cone T ⊆ A) ∧
      ¬ supportedExtension coneFilter := by
  refine ⟨cone_proper,cone_invariant,?_,no_supported_extension⟩
  rintro A ⟨T,hT⟩
  exact ⟨T,cone_admissible T,hT⟩

end HajnalProducts

end
