module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace PowerRigidityModel

section
namespace ProjectiveSupports

open Set Function

variable {A : Type*} (G : Subgroup (Equiv.Perm A))

/-- Fixing each point of a finite support. -/
def Fixes (σ : Equiv.Perm A) (E : Finset A) := ∀ a ∈ E, σ a = a

/-- Subsets in the finite point-support interpretation are those fixed by a
pointwise stabilizer of some finite set. -/
def Supported (S : Set A) : Prop :=
  ∃ E : Finset A, ∀ σ ∈ G, Fixes σ E → ∀ a, σ a ∈ S ↔ a ∈ S

/-- Amorphousness for the internal power set of a permutation interpretation. -/
def Amorphous : Prop := Infinite A ∧ ∀ S : Set A, Supported G S → S.Finite ∨ Sᶜ.Finite

/-- A map into a type with trivial action is constant under the stabilizer of
its finite support. -/
def Invariant {ι B : Type*} (f : (ι → A) → B) (E : Finset A) : Prop :=
  ∀ σ ∈ G, Fixes σ E → ∀ v, f (σ ∘ v) = f v

/-- A supported map from the atoms into any type with trivial action has
finite image. An infinite image can be split externally into two infinite
pieces whose inverse images have the same finite support. -/
theorem finite_image_one (am : Amorphous G) {B : Type*} (f : A → B) (E : Finset A)
    (hf : ∀ σ ∈ G, Fixes σ E → ∀ a, f (σ a) = f a) : (range f).Finite := by
  classical
  by_contra large
  let e := Set.Infinite.natEmbedding (range f) large
  let t (j : ℕ) := (e j).val
  have tinj : Injective t := Subtype.val_injective.comp e.injective
  choose b hb using fun j : ℕ => (e j).property
  let S := range (fun j : ℕ => t (2*j))
  have supp : Supported G (f ⁻¹' S) := ⟨E,fun σ hm fix a => by simp [hf σ hm fix a]⟩
  have binj : Injective b := fun i j h => tinj ((hb i).symm.trans ((congrArg f h).trans (hb j)))
  rcases am.2 _ supp with even | odd
  · apply (Set.infinite_range_of_injective (f := fun j : ℕ => b (2*j)) (binj.comp (by intro i j h; dsimp at h; omega)))
    apply even.subset
    rintro _ ⟨j,rfl⟩
    exact ⟨j,(hb _).symm⟩
  · apply (Set.infinite_range_of_injective (f := fun j : ℕ => b (2*j+1)) (binj.comp (by intro i j h; dsimp at h; omega)))
    apply odd.subset
    rintro _ ⟨j,rfl⟩ ⟨i,h⟩
    have bad := tinj (h.trans (hb (2*j+1)))
    omega

/-- The same finite-image conclusion for every finite Cartesian power. The
set of row images is itself an invariant function of the remaining entries. -/
theorem finite_image_tuple (am : Amorphous G) {B : Type*} (n : ℕ) (f : (Fin n → A) → B)
    (E : Finset A) (hf : Invariant G f E) : (range f).Finite := by
  classical
  induction n generalizing B with
  | zero => exact finite_range f
  | succ n ih =>
    let row (v : Fin n → A) := range (fun a : A => f (Fin.snoc v a))
    have comp (σ : Equiv.Perm A) (v : Fin n → A) (a : A) : σ ∘ Fin.snoc v a = Fin.snoc (σ ∘ v) (σ a) := by
      funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
    have stable : Invariant G row E := by
      intro σ hg fix v
      ext b
      constructor
      · rintro ⟨a,rfl⟩
        refine ⟨σ.symm a,?_⟩
        have eq := hf σ hg fix (Fin.snoc v (σ.symm a))
        simpa [comp] using eq.symm
      · rintro ⟨a,rfl⟩
        exact ⟨σ a,by simpa only [comp] using hf σ hg fix (Fin.snoc v a)⟩
    have rows := ih row stable
    have small (v : Fin n → A) : (row v).Finite := by
      apply finite_image_one G am _ (E ∪ Finset.univ.image v)
      intro σ hg fix a
      have before : σ ∘ v = v := funext fun i => fix _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have eq := hf σ hg (fun b hb => fix _ (Finset.mem_union_left _ hb)) (Fin.snoc v a)
      rwa [comp,before] at eq
    apply (rows.sUnion (by rintro _ ⟨v,rfl⟩; exact small v)).subset
    rintro _ ⟨v,rfl⟩
    exact ⟨row (v ∘ Fin.castSucc),⟨_,rfl⟩,v (Fin.last n),congrArg f (Fin.snoc_init_self v)⟩

/-- Finite index types can name tuple coordinates in any order. -/
theorem finite_image (am : Amorphous G) {ι : Type} [Finite ι] {B : Type*} (f : (ι → A) → B)
    (E : Finset A) (hf : Invariant G f E) : (range f).Finite := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let h (v : Fin (Fintype.card ι) → A) := f (v ∘ e)
  apply (finite_image_tuple G am _ h E (fun σ hg fix v => hf σ hg fix (v ∘ e))).subset
  rintro _ ⟨v,rfl⟩
  refine ⟨v ∘ e.symm,?_⟩
  simp [h,Function.comp_assoc]

end ProjectiveSupports
end

section
namespace AmorphousSymmetries
open Set ProjectiveSupports
open scoped Classical

variable {A : Type*}
abbrev GroupOn (A : Type*) := Subgroup (Equiv.Perm A)

def stabilizer (G : GroupOn A) (E : Finset A) : GroupOn A where
  carrier := {g | g ∈ G ∧ Fixes g E}
  one_mem' := ⟨G.one_mem,fun _ _ => rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨G.mul_mem hg.1 hh.1,fun a ha => by
    change g (h a) = a; rw [hh.2 _ ha,hg.2 _ ha]⟩
  inv_mem' := fun {g} hg => ⟨G.inv_mem hg.1,fun a ha => g.injective (by simp [hg.2 a ha])⟩

def invariant (G : GroupOn A) (E : Finset A) (R : A → A → Prop) : Prop :=
  ∀ g : stabilizer G E, ∀ x y, R (g.val x) (g.val y) ↔ R x y

theorem restrict {G : GroupOn A} {E F : Finset A} {R : A → A → Prop}
    (le : E ⊆ F) (h : invariant G E R) : invariant G F R :=
  fun g => h ⟨g.val,g.property.1,fun x hx => g.property.2 x (le hx)⟩

theorem sections {G : GroupOn A} {E : Finset A} {R : A → A → Prop}
    (h : invariant G E R) (x : A) : Supported G (R x) := by
  classical
  refine ⟨insert x E,fun g hg fix y => ?_⟩
  let σ : stabilizer G E := ⟨g,hg,fun z hz => fix z (Finset.mem_insert_of_mem hz)⟩
  have eq := h σ x y
  change R (g x) (g y) ↔ R x y at eq
  rwa [fix x (Finset.mem_insert_self ..)] at eq

theorem row_image {G : GroupOn A} {E : Finset A} {R : A → A → Prop}
    (h : invariant G E R) (g : stabilizer G E) (x : A) : g.val '' R x = R (g.val x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩; exact (h g x z).mpr hz
  · intro hy
    change R (g.val x) y at hy
    refine ⟨g.val.symm y,?_,g.val.apply_symm_apply _⟩
    exact (h g x _).mp (by simpa using hy)

def normal (R : A → A → Prop) (x y : A) : Prop := if Set.Finite (R x) then R x y else ¬ R x y

theorem normal_invariant {G : GroupOn A} {E : Finset A} {R : A → A → Prop}
    (h : invariant G E R) : invariant G E (normal R) := by
  intro g x y
  have hf : Set.Finite (R (g.val x)) ↔ Set.Finite (R x) := (row_image h g x) ▸ finite_image_iff g.val.injective.injOn
  by_cases hx : Set.Finite (R x) <;> simp [normal,hf,hx,h g]

theorem finite_rows {G : GroupOn A} (am : Amorphous G) {E : Finset A} {R : A → A → Prop}
    (h : invariant G E R) (x : A) : Set.Finite (normal R x) := by
  by_cases hx : Set.Finite (R x)
  · exact hx.subset (fun y hy => by change R x y; simpa [normal,hx] using (show normal R x y from hy))
  · have c := (am.2 (R x) (sections h x)).resolve_left hx
    exact c.subset (fun y hy => by change ¬ R x y; simpa [normal,hx] using (show normal R x y from hy))

def exceptional (D : A → A → Prop) : Set A := {y | {x | D x y}.Infinite}

theorem finite_exceptional {G : GroupOn A} (am : Amorphous G) {E : Finset A} {D : A → A → Prop}
    (h : invariant G E D) (fin : ∀ x, Set.Finite (D x)) : (exceptional D).Finite := by
  classical
  haveI := am.1
  have f := finite_image_one G am (fun x => Set.ncard (D x)) E (fun g hg fix x => by
    rw [← row_image h ⟨g,hg,fix⟩ x]; exact ncard_image_of_injective _ g.injective)
  obtain ⟨d,bound⟩ := f.bddAbove
  by_contra inf
  obtain ⟨ys,sub,card⟩ := (show (exceptional D).Infinite from inf).exists_subset_card_eq (d+1)
  have co (y : A) (hy : y ∈ ys) : {x | ¬ D x y}.Finite :=
    (am.2 {x | D x y} (sections (R := fun a b => D b a) (fun g a b => h g b a) y)).resolve_left (sub hy)
  have small := ys.finite_toSet.biUnion co
  obtain ⟨x,hx⟩ := small.infinite_compl.nonempty
  have all : (ys : Set A) ⊆ D x := by
    intro y hy
    by_contra no
    exact hx (mem_iUnion₂.mpr ⟨y,hy,no⟩)
  have le := ncard_le_ncard all (fin x)
  have up := bound (mem_range_self x)
  rw [ncard_coe_finset,card] at le
  omega

/-- Each point outside this finite union has finite degree in every
row-normalized predicate in either direction. -/
theorem trim {G : GroupOn A} (am : Amorphous G) {J : Type*} [Finite J] {E : Finset A}
    (R : J → A → A → Prop) (h : ∀ j, invariant G E (R j)) :
    ∃ T : Finset A, E ⊆ T ∧ ∀ j, ∀ x ∉ T, Set.Finite (normal (R j) x) ∧
      {y | normal (R j) y x}.Finite := by
  classical
  have small := finite_iUnion (fun j => finite_exceptional am (normal_invariant (h j)) (finite_rows am (h j)))
  let T := E ∪ small.toFinset
  refine ⟨T,Finset.subset_union_left,?_⟩
  intro j x hx
  refine ⟨finite_rows am (h j) x,?_⟩
  by_contra nx
  exact hx (Finset.mem_union_right E (small.mem_toFinset.mpr (mem_iUnion.mpr ⟨j,nx⟩)))

end AmorphousSymmetries
end

section
namespace AmorphousSymmetries
open Set ProjectiveSupports
open scoped Classical
variable {A : Type*} {G : GroupOn A}

def orbit (G : GroupOn A) (E : Finset A) (x : A) := MulAction.orbit (stabilizer G E) x

theorem few_orbits (am : Amorphous G) (E : Finset A) : (range (orbit G E)).Finite :=
  finite_image_one G am _ E (fun g hg fix x =>
    MulAction.orbit_smul (G := stabilizer G E) (⟨g,hg,fix⟩ : stabilizer G E) x)

def core (G : GroupOn A) (E : Finset A) := {x | (orbit G E x).Finite}

theorem core_finite (am : Amorphous G) (E : Finset A) : (core G E).Finite := by
  let S := {s ∈ range (orbit G E) | s.Finite}
  have small : S.Finite := (few_orbits am E).subset (fun _ h => h.1)
  apply (small.sUnion (fun _ h => h.2)).subset
  intro x hx
  exact mem_sUnion.mpr ⟨orbit G E x,⟨mem_range_self x,hx⟩,MulAction.mem_orbit_self x⟩

theorem next_finite {E : Finset A} {N : A → A → Prop} (inv : invariant G E N)
    (finiteN : ∀ v, Set.Finite (N v)) {x y : A} (xy : N x y) (hx : x ∈ core G E) :
    y ∈ core G E := by
  have small := (show (orbit G E x).Finite from hx).biUnion (fun z _ => finiteN z)
  apply small.subset
  rintro v ⟨g,rfl⟩
  exact mem_iUnion₂.mpr ⟨g.val x,⟨g,rfl⟩,(inv g x y).mpr xy⟩

abbrev Reach (N : A → A → Prop) := Relation.EqvGen N
def component (N : A → A → Prop) (x : A) : Set A := {y | Reach N x y}

theorem component_finite (am : Amorphous G) {E : Finset A} {N : A → A → Prop}
    (inv : invariant G E N) (finiteN : ∀ v, Set.Finite (N v))
    (sym : ∀ {u v}, N u v → N v u) (x : A) : (component N x).Finite := by
  classical
  let F := insert x E
  have hN : invariant G F N := restrict (Finset.subset_insert ..) inv
  have along {u v : A} (path : Reach N u v) : u ∈ core G F ↔ v ∈ core G F := by
    induction path with
    | rel a b edge => exact ⟨next_finite hN finiteN edge,next_finite hN finiteN (sym edge)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have fx : x ∈ core G F := (finite_singleton x).subset (by
    rintro y ⟨g,rfl⟩
    exact g.property.2 x (Finset.mem_insert_self ..))
  exact (core_finite am F).subset (fun y p => (along p).mp fx)

theorem transport {E : Finset A} {N : A → A → Prop} (inv : invariant G E N)
    (g : stabilizer G E) {x y : A} (p : Reach N x y) : Reach N (g.val x) (g.val y) := by
  induction p with
  | rel a b e => exact .rel _ _ ((inv g a b).mpr e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

/-- Some component has a disjoint translate by a permutation that fixes
the parameter support. -/
theorem two_components (am : Amorphous G) {E : Finset A} {N : A → A → Prop}
    (inv : invariant G E N) (finiteN : ∀ v, Set.Finite (N v)) (sym : ∀ {u v}, N u v → N v u) :
    ∃ (x : A) (g : stabilizer G E), g.val x ∉ component N x := by
  haveI := am.1
  obtain ⟨x,hx⟩ := (core_finite am E).infinite_compl.nonempty
  by_contra! none
  apply hx
  apply (component_finite am inv finiteN sym x).subset
  rintro y ⟨g,rfl⟩
  exact none x g

end AmorphousSymmetries
end

section
namespace AmorphousSymmetries
open Set ProjectiveSupports
open scoped Classical
variable {A : Type*} {G : GroupOn A} {E : Finset A} {N : A → A → Prop}

/-- Each point is moved by an element of the common stabilizer. On each
connected component this choice of element is constant. -/
theorem exchange (inv : invariant G E N) (x : A) (g : stabilizer G E)
    (sep : g.val x ∉ component N x) :
    ∃ (k : A → stabilizer G E) (p : Equiv.Perm A),
      (∀ a, p a = (k a).val a) ∧ (∀ a b, N a b → k a = k b) ∧
      (∀ a, p (p a) = a) ∧ p x ≠ x ∧
      {a | p a ≠ a} ⊆ component N x ∪ component N (g.val x) := by
  classical
  let C := component N x
  let D := component N (g.val x)
  have dis {a : A} (ca : a ∈ C) (da : a ∈ D) := sep (Relation.EqvGen.trans _ _ _ ca (.symm _ _ da))
  have toD {a : A} (ca : a ∈ C) : g.val a ∈ D := transport inv g ca
  have toC {a : A} (da : a ∈ D) : g.val.symm a ∈ C := by
    have q := transport inv g⁻¹ da
    change Reach N (g.val.symm (g.val x)) (g.val.symm a) at q
    rwa [Equiv.symm_apply_apply] at q
  let k (a : A) : stabilizer G E := if a ∈ C then g else if a ∈ D then g⁻¹ else 1
  let f (a : A) := (k a).val a
  have sq (a : A) : f (f a) = a := by
    by_cases ca : a ∈ C
    · have gd := toD ca
      have gc : g.val a ∉ C := fun c => dis c gd
      simp [f,k,ca,gd,gc]
    by_cases da : a ∈ D
    · have gc := toC da
      simp [f,k,ca,da,gc]
    · simp [f,k,ca,da]
  let p : Equiv.Perm A := ⟨f,f,sq,sq⟩
  refine ⟨k,p,fun _ => rfl,?_,sq,?_,?_⟩
  · intro a b edge
    have same (z : A) : a ∈ component N z ↔ b ∈ component N z :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ h (.rel _ _ edge),
       fun h => Relation.EqvGen.trans _ _ _ h (.symm _ _ (.rel _ _ edge))⟩
    simp only [k,C,D,same x,same (g.val x)]
  · intro eq
    have cx : x ∈ C := Relation.EqvGen.refl _
    have eq' : g.val x = x := by simpa [p,f,k,cx] using eq
    exact sep (by rw [eq']; exact cx)
  · intro a h
    by_contra! ha
    have ac : a ∉ C := fun c => ha (Or.inl c)
    have ad : a ∉ D := fun d => ha (Or.inr d)
    exact h (by simp [p,f,k,ac,ad])

/-- A permutation moving finitely many atoms has finite support as a
function, even if the ambient action group does not contain that permutation. -/
theorem supported_perm (G : GroupOn A) (p : Equiv.Perm A) (f : {a | p a ≠ a}.Finite) :
    ∃ T : Finset A, ∀ g : stabilizer G T, ∀ a, p (g.val a) = g.val (p a) := by
  classical
  refine ⟨f.toFinset,fun g a => ?_⟩
  have fixed (z : A) (hz : p z ≠ z) : g.val z = z := g.property.2 z (f.mem_toFinset.mpr hz)
  by_cases h : p a = a
  · rw [h]
    by_contra neq
    have eq := g.val.injective (fixed (g.val a) neq)
    exact neq (by rw [eq]; exact h)
  · rw [fixed a h,fixed (p a) (fun eq => h (p.injective eq))]

end AmorphousSymmetries
end

section
namespace AmorphousSymmetries
open Set ProjectiveSupports
open scoped Classical
variable {A : Type*} {G : GroupOn A} {J : Type*} [Finite J]

theorem binary_involution (am : Amorphous G) (R : J → A → A → Prop)
    (E : Finset A) (h : ∀ j, invariant G E (R j)) (F : Finset A) :
    ∃ p : Equiv.Perm A, (∃ a, p a ≠ a) ∧ (∀ a, p (p a) = a) ∧
      (∀ a ∈ F, p a = a) ∧ {a | p a ≠ a}.Finite ∧
      (∀ j a b, R j (p a) (p b) ↔ R j a b) ∧
      ∃ S : Finset A, ∀ g : stabilizer G S, ∀ a, p (g.val a) = g.val (p a) := by
  classical
  obtain ⟨T,inc,finiteN⟩ := trim am R (fun j => restrict (Finset.subset_union_left (s₂ := F)) (h j))
  have incE : E ⊆ T := Finset.subset_union_left.trans inc
  have inv (j : J) := restrict incE (h j)
  let N (a b : A) := a ∉ T ∧ b ∉ T ∧ ∃ j, normal (R j) a b ∨ normal (R j) b a
  have stable (g : stabilizer G T) (a : A) : g.val a ∈ T ↔ a ∈ T := by
    constructor
    · intro mem
      exact g.val.injective (g.property.2 _ mem) ▸ mem
    · intro mem; rwa [g.property.2 _ mem]
  have invN : invariant G T N := by
    intro g a b
    simp only [N,stable]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    exact exists_congr fun j => or_congr (normal_invariant (inv j) g a b) (normal_invariant (inv j) g b a)
  have finitary (a : A) : Set.Finite (N a) := by
    by_cases ha : a ∈ T
    · exact finite_empty.subset (fun b hb => (hb.1 ha).elim)
    · apply (finite_iUnion (fun j => ((finiteN j a ha).1).union ((finiteN j a ha).2))).subset
      rintro b ⟨_,_,j,edge⟩
      exact mem_iUnion.mpr ⟨j,edge⟩
  have sym {a b : A} (edge : N a b) : N b a := by
    obtain ⟨ha,hb,j,e⟩ := edge
    exact ⟨hb,ha,j,e.symm⟩
  obtain ⟨x,g,sep⟩ := two_components am invN finitary sym
  obtain ⟨k,p,move,along,sq,ne,bound⟩ := exchange invN x g sep
  have sm := ((component_finite am invN finitary sym x).union (component_finite am invN finitary sym (g.val x))).subset bound
  have fixed (a : A) (ha : a ∈ T) : p a = a := (move a).trans ((k a).property.2 a ha)
  have transfer (j : J) (a b : A) (e : normal (R j) a b) : normal (R j) (p a) (p b) := by
    by_cases ha : a ∈ T
    · rw [fixed a ha,move b,← (k b).property.2 a ha]
      exact (normal_invariant (inv j) (k b) a b).mpr e
    by_cases hb : b ∈ T
    · rw [fixed b hb,move a,← (k a).property.2 b hb]
      exact (normal_invariant (inv j) (k a) a b).mpr e
    rw [move a,move b,← along a b ⟨ha,hb,j,Or.inl e⟩]
    exact (normal_invariant (inv j) (k a) a b).mpr e
  refine ⟨p,⟨x,ne⟩,sq,fun a ha => fixed a (inc (Finset.mem_union_right E ha)),sm,?_,supported_perm G p sm⟩
  intro j a b
  have niff : normal (R j) (p a) (p b) ↔ normal (R j) a b :=
    ⟨fun e => by simpa only [sq] using transfer j (p a) (p b) e,transfer j a b⟩
  have hf : Set.Finite (R j (p a)) ↔ Set.Finite (R j a) := by
    rw [move a,← row_image (inv j) (k a) a]; exact finite_image_iff (k a).val.injective.injOn
  by_cases fin : Set.Finite (R j a)
  · simpa [normal,hf,fin] using niff
  · have neg : ¬ R j (p a) (p b) ↔ ¬ R j a b := by simpa [normal,hf,fin] using niff
    exact not_iff_not.mp neg

/-- A common supported involution for every member of a finite unary and
binary language, with any prescribed finite set of fixed points. -/
theorem finite_language {I : Type*} [Finite I] (am : Amorphous G)
    (U : I → A → Prop) (R : J → A → A → Prop) (E : Finset A)
    (hu : ∀ i, ∀ g : stabilizer G E, ∀ x, U i (g.val x) ↔ U i x)
    (hr : ∀ j, invariant G E (R j)) (F : Finset A) :
    ∃ p : Equiv.Perm A, (∃ a, p a ≠ a) ∧ (∀ a, p (p a) = a) ∧
      (∀ a ∈ F, p a = a) ∧ {a | p a ≠ a}.Finite ∧
      (∀ i x, U i (p x) ↔ U i x) ∧ (∀ j x y, R j (p x) (p y) ↔ R j x y) ∧
      ∃ S : Finset A, ∀ g : stabilizer G S, ∀ a, p (g.val a) = g.val (p a) := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  let structureRel : I ⊕ J → A → A → Prop := Sum.elim (fun i a _ => U i a) R
  have inv (z : I ⊕ J) : invariant G E (structureRel z) := by
    cases z with
    | inl i => exact fun g x _ => hu i g x
    | inr j => exact hr j
  obtain ⟨p,ne,sq,fix,sm,pres,supp⟩ := binary_involution am structureRel E inv F
  exact ⟨p,ne,sq,fix,sm,fun i x => pres (.inl i) x x,fun j => pres (.inr j),supp⟩

end AmorphousSymmetries
end

section
namespace BooleanAtomGeometry
open Set ProjectiveSupports AmorphousSymmetries
open scoped Classical
abbrev K := ZMod 2
abbrev V := ℕ →₀ K

def e (i : ℕ) : V := Finsupp.single i 1

theorem e_ne (i : ℕ) : e i ≠ 0 := by simp [e]

theorem bit {b : K} (h : b ≠ 0) : b = 1 := by
  fin_cases b
  · exact False.elim (h rfl)
  · rfl

theorem twice (v : V) : v + v = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (v i)

def linear : GroupOn V where
  carrier := {g | ∀ x y, g (x+y) = g x + g y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh x y => by change g (h (x+y)) = _; rw [hh,hg]; rfl
  inv_mem' := fun {g} hg x y => g.injective (by
    change g (g.symm (x+y)) = g (g.symm x + g.symm y)
    rw [hg,g.apply_symm_apply,g.apply_symm_apply,g.apply_symm_apply])

def coords (E : Finset V) := E.biUnion Finsupp.support

theorem zero_off {E : Finset V} {v : V} (hv : v ∈ E) {i : ℕ} (hi : i ∉ coords E) :
    v i = 0 := by
  by_contra h
  exact hi (Finset.mem_biUnion.mpr ⟨v,hv,Finsupp.mem_support_iff.mpr h⟩)

def box (S : Finset ℕ) : Set V := {v | ∀ i ∉ S, v i = 0}

theorem box_finite (S : Finset ℕ) : (box S).Finite := by
  let f (v : box S) : S → K := fun i => v.val i
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext; ext i
    by_cases h : i ∈ S
    · exact congrFun eq ⟨i,h⟩
    · rw [x.property i h,y.property i h]
  exact Finite.of_injective f inj

noncomputable def shear (p : V →+ K) (u : V) (hu : p u = 0) : Equiv.Perm V := by
  let f (x : V) := x + p x • u
  have sq (x : V) : f (f x) = x := by
    by_cases h : p x = 0
    · simp [f,h]
    · have h' := bit h
      simp only [f,h',one_smul,map_add,hu,add_zero,add_assoc,twice]
  exact ⟨f,f,sq,sq⟩

theorem shear_apply (p : V →+ K) (u : V) (hu : p u = 0) (x : V) :
    shear p u hu x = x + p x • u := rfl

theorem shear_linear (p : V →+ K) (u : V) (hu : p u = 0) : shear p u hu ∈ linear := by
  intro x y
  simp only [shear_apply,map_add,add_smul]
  abel

def coord (i : ℕ) : V →+ K where
  toFun v := v i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem transitive_off {S : Finset ℕ} {x y : V} (hx : x ∉ box S) (hy : y ∉ box S) :
    ∃ p : V →+ K, p x = 1 ∧ p y = 1 ∧ ∀ z ∈ box S, p z = 0 := by
  change ¬ ∀ i ∉ S, x i = 0 at hx
  change ¬ ∀ i ∉ S, y i = 0 at hy
  push Not at hx hy
  by_cases both : ∃ i ∉ S, x i ≠ 0 ∧ y i ≠ 0
  · obtain ⟨i,hi,a,b⟩ := both
    exact ⟨coord i,bit a,bit b,fun z hz => hz i hi⟩
  obtain ⟨i,hi,xi⟩ := hx; obtain ⟨j,hj,yj⟩ := hy
  have yi : y i = 0 := by by_contra no; exact both ⟨i,hi,xi,no⟩
  have xj : x j = 0 := by by_contra no; exact both ⟨j,hj,no,yj⟩
  refine ⟨coord i + coord j,?_,?_,?_⟩
  · change x i + x j = 1; simp [bit xi,xj]
  · change y i + y j = 1; simp [yi,bit yj]
  · intro z hz; change z i + z j = 0; rw [hz i hi,hz j hj,add_zero]

theorem move_outside (E : Finset V) {x y : V} (hx : x ∉ box (coords E)) (hy : y ∉ box (coords E)) :
    ∃ g : stabilizer linear E, g.val x = y := by
  obtain ⟨p,px,py,zero⟩ := transitive_off hx hy
  have h : p (x+y) = 0 := by simp [px,py,CharTwo.add_self_eq_zero]
  let g := shear p (x+y) h
  refine ⟨⟨g,shear_linear p (x+y) h,fun z hz => ?_⟩,?_⟩
  · have vanish := zero z (fun _ hi => zero_off hz hi)
    simp [g,shear_apply,vanish]
  · simp [g,shear_apply,px,← add_assoc,twice]

theorem atoms_amorphous : Amorphous linear := by
  classical
  have inj : Function.Injective e := by
    intro i j eq
    by_contra h
    have := congrArg (fun v : V => v i) eq
    simp [e,Finsupp.single_apply,h,Ne.symm h] at this
  haveI : Infinite V := Infinite.of_injective e inj
  refine ⟨inferInstance,?_⟩
  rintro S ⟨E,fix⟩
  let B := box (coords E)
  have small : B.Finite := box_finite _
  by_cases h : S ⊆ B
  · exact Or.inl (small.subset h)
  · obtain ⟨x,hx,out⟩ := Set.not_subset.mp h
    apply Or.inr; apply small.subset
    intro y hy
    by_contra no
    obtain ⟨g,gm⟩ := move_outside E out no
    exact hy (gm ▸ (fix g.val g.property.1 g.property.2 x).mpr hx)

end BooleanAtomGeometry
end

section
namespace BooleanAtomGeometry
open Set ProjectiveSupports AmorphousSymmetries
open scoped Classical

/-- An internal permutation, represented by a ground permutation commuting
with the pointwise stabilizer of a finite set of parameters. -/
def internalPerm (f : Equiv.Perm V) : Prop :=
  ∃ E : Finset V, ∀ g : stabilizer linear E, ∀ x, f (g.val x) = g.val (f x)

theorem centralizer (f : Equiv.Perm V) (hf : internalPerm f) (add : ∀ a b, f (a+b) = f a + f b) :
    f = 1 := by
  obtain ⟨E,hE⟩ := hf
  have z : f 0 = 0 := by have h := add 0 0; simpa [twice] using h
  have fixed (j : ℕ) : f (e j) = e j := by
    let i := (coords E ∪ {j}).sup id + 1
    have ni : i ∉ coords E := by
      intro h
      have le := Finset.le_sup (f := id) (Finset.mem_union_left {j} h)
      change i ≤ (coords E ∪ {j}).sup id at le
      dsimp [i] at le; omega
    have ne : i ≠ j := by
      have le := Finset.le_sup (f := id) (Finset.mem_union_right (coords E) (Finset.mem_singleton_self j))
      change j ≤ (coords E ∪ {j}).sup id at le
      dsimp [i]; omega
    have zero : coord i (e j) = 0 := by change Finsupp.single j (1 : K) i = 0; simp [Finsupp.single_apply,ne,ne.symm]
    let g := shear (coord i) (e j) zero
    have fix (v : V) (hv : v ∈ E) : g v = v := by
      change v + v i • e j = v
      rw [zero_off hv ni,zero_smul,add_zero]
    have eq := hE ⟨g,shear_linear (coord i) (e j) zero,fix⟩ (e i)
    change f (e i + coord i (e i) • e j) = f (e i) + coord i (f (e i)) • e j at eq
    have hunit : coord i (e i) = 1 := by change Finsupp.single i (1 : K) i = 1; simp
    rw [hunit,one_smul,add] at eq
    have same := add_left_cancel eq
    by_cases c : coord i (f (e i)) = 0
    · have zero' : f (e j) = 0 := by simpa [c] using same
      exact False.elim (e_ne j (f.injective (zero'.trans z.symm)))
    · simpa [bit c] using same
  apply Equiv.ext
  intro v
  change f v = v
  induction v using Finsupp.induction_linear with
  | zero => exact z
  | add a b ha hb => rw [add,ha,hb]
  | single i c =>
    by_cases h : c = 0
    · simpa [h] using z
    · rw [bit h]; exact fixed i

/-- Finite subsets and the whole atom domain belong to the internal power set. -/
abbrev Power := {S : Set V // Supported linear S}

theorem finite_supported (S : Set V) (fin : S.Finite) : Supported linear S := by
  classical
  refine ⟨fin.toFinset,fun g _ fix a => ?_⟩
  constructor
  · intro h
    exact g.injective (fix _ (fin.mem_toFinset.mpr h)) ▸ h
  · intro h; rwa [fix a (fin.mem_toFinset.mpr h)]

def singleton (x : V) : Power := ⟨{x},finite_supported _ (finite_singleton _)⟩
def whole : Power := ⟨univ,∅,fun _ _ _ _ => Iff.rfl⟩

theorem single_inj : Function.Injective singleton := fun _ _ eq =>
  Set.singleton_injective (congrArg Subtype.val eq)

def productSupport (p : Equiv.Perm Power) : Prop :=
  ∃ E : Finset V, ∀ g : stabilizer linear E, ∀ S T : Power, g.val '' S.val = T.val →
    g.val '' (p S).val = (p T).val

end BooleanAtomGeometry
end

section
namespace BooleanAtomGeometry
open Set ProjectiveSupports AmorphousSymmetries
open scoped Classical

def isPoint (S : Power) := ∃ a, singleton a = S
def closedAdd (S : Set V) := 0 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S

/-- Directed singleton incidence and loops marking additive subspaces. The
loop test also distinguishes zero from the other singleton vertices. -/
def relation (S T : Power) : Prop :=
  (∃ a, S = singleton a ∧ ¬ isPoint T ∧ a ∈ T.val) ∨ (S = T ∧ closedAdd S.val)

theorem whole_big : ¬ isPoint whole := by
  rintro ⟨a,h⟩
  have single : ({a} : Set V) = univ := congrArg Subtype.val h
  have tiny : Set.Finite (Set.univ : Set V) := single ▸ Set.finite_singleton a
  have := atoms_amorphous.1
  exact Set.infinite_univ tiny

theorem point_iff (S : Power) : isPoint S ↔ ∃ T, S ≠ T ∧ relation S T := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨whole,fun eq => whole_big ⟨a,eq⟩,Or.inl ⟨a,rfl,whole_big,trivial⟩⟩
  · rintro ⟨T,ne,h | h⟩
    · obtain ⟨a,eq,_,_⟩ := h; exact ⟨a,eq.symm⟩
    · exact False.elim (ne h.1)

theorem loop_iff (S : Power) : relation S S ↔ closedAdd S.val := by
  constructor
  · rintro (⟨a,eq,bad,_⟩ | h)
    · exact False.elim (bad ⟨a,eq.symm⟩)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl,h⟩

theorem incidence {S : Power} (h : ¬ isPoint S) (a : V) :
    relation (singleton a) S ↔ a ∈ S.val := by
  constructor
  · rintro (⟨b,eq,_,hb⟩ | eq)
    · exact single_inj eq ▸ hb
    · exact False.elim (h ⟨a,eq.1⟩)
  · exact fun mem => Or.inl ⟨a,rfl,h,mem⟩

def respects (p : Equiv.Perm Power) := ∀ S T, relation (p S) (p T) ↔ relation S T

theorem point_preserved {p : Equiv.Perm Power} (h : respects p) (S : Power) :
    isPoint (p S) ↔ isPoint S := by
  rw [point_iff,point_iff]
  constructor
  · rintro ⟨T,ne,r⟩
    refine ⟨p.symm T,fun eq => ne (by rw [eq,p.apply_symm_apply]),?_⟩
    exact (h S (p.symm T)).mp (by simpa using r)
  · rintro ⟨T,ne,r⟩
    exact ⟨p T,fun eq => ne (p.injective eq),(h _ _).mpr r⟩

theorem point_action {p : Equiv.Perm Power} (h : respects p) :
    ∃ f : Equiv.Perm V, ∀ a, p (singleton a) = singleton (f a) := by
  have im (a : V) : isPoint (p (singleton a)) := (point_preserved h _).mpr ⟨a,rfl⟩
  let f (a : V) := (im a).choose
  have lift (a : V) : p (singleton a) = singleton (f a) := (im a).choose_spec.symm
  have inj : Function.Injective f := fun a b eq => single_inj (p.injective ((lift a).trans
    ((congrArg singleton eq).trans (lift b).symm)))
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨S,hs⟩ := p.surjective (singleton b)
    have pt : isPoint S := (point_preserved h S).mp ⟨b,hs.symm⟩
    obtain ⟨a,rfl⟩ := pt
    exact ⟨a,single_inj ((lift a).symm.trans hs)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,lift⟩

theorem image_action {p : Equiv.Perm Power} (h : respects p) {f : Equiv.Perm V}
    (lift : ∀ a, p (singleton a) = singleton (f a)) (S : Power) :
    (p S).val = f '' S.val := by
  by_cases pt : isPoint S
  · obtain ⟨a,rfl⟩ := pt
    rw [lift]
    exact (Set.image_singleton (f := f) (a := a)).symm
  have big := fun e => pt ((point_preserved h _).mp e)
  ext b
  obtain ⟨a,rfl⟩ := f.surjective b
  have inImage : f a ∈ f '' S.val ↔ a ∈ S.val := by
    constructor
    · rintro ⟨z,hz,eq⟩; exact f.injective eq ▸ hz
    · exact fun ha => ⟨a,ha,rfl⟩
  rw [inImage,← incidence big,← incidence pt,← lift,h]

theorem supported_points {p : Equiv.Perm Power} (hp : productSupport p) {f : Equiv.Perm V}
    (lift : ∀ a, p (singleton a) = singleton (f a)) : internalPerm f := by
  obtain ⟨E,supp⟩ := hp
  refine ⟨E,fun g x => ?_⟩
  have i : g.val '' (singleton x).val = (singleton (g.val x)).val := Set.image_singleton
  have eq := supp g _ _ i
  rw [lift,lift] at eq
  change g.val '' {f x} = {f (g.val x)} at eq
  rw [Set.image_singleton] at eq
  exact (Set.singleton_injective eq).symm

theorem finitePlane (x y : V) : closedAdd ({0,x,y,x+y} : Set V) := by
  refine ⟨by simp,?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [add_assoc,add_comm,add_left_comm,twice]

theorem recovered_add {p : Equiv.Perm Power} (h : respects p) {f : Equiv.Perm V}
    (lift : ∀ a, p (singleton a) = singleton (f a)) (x y : V) : f (x+y) = f x + f y := by
  have closed (S : Power) (hs : closedAdd S.val) : closedAdd (f '' S.val) := by
    rw [← image_action h lift]
    exact (loop_iff _).mp ((h S S).mpr ((loop_iff S).mpr hs))
  have zero : f 0 = 0 := by
    have c0 : closedAdd (singleton 0).val := by
      refine ⟨rfl,fun a ha b hb => ?_⟩
      change a+b = 0
      rw [show a=0 from ha,show b=0 from hb,add_zero]
    have mem := (closed (singleton 0) c0).1
    change 0 ∈ f '' ({0} : Set V) at mem
    rw [Set.image_singleton] at mem
    exact (Set.mem_singleton_iff.mp mem).symm
  by_cases x0 : x = 0
  · simp [x0,zero]
  by_cases y0 : y = 0
  · simp [y0,zero]
  by_cases xy : x=y
  · simp [xy,twice,zero]
  let S : Power := ⟨{0,x,y,x+y},finite_supported _ (by simp)⟩
  have hc := closed S (finitePlane x y)
  have mem := hc.2 (f x) ⟨x,by simp [S],rfl⟩ (f y) ⟨y,by simp [S],rfl⟩
  change f x + f y ∈ f '' ({0,x,y,x+y} : Set V) at mem
  simp only [Set.image_insert_eq,Set.image_singleton,mem_insert_iff,mem_singleton_iff,zero] at mem
  rcases mem with h₀ | h₁ | h₂ | answer
  · have eq : f x = f y := by
      calc f x = f x + (f y + f y) := by rw [twice,add_zero]
           _ = f y := by rw [← add_assoc,h₀,zero_add]
    exact False.elim (xy (f.injective eq))
  · exact False.elim (y0 (f.injective ((add_left_cancel (h₁.trans (add_zero _).symm)).trans zero.symm)))
  · exact False.elim (x0 (f.injective ((add_right_cancel (h₂.trans (zero_add _).symm)).trans zero.symm)))
  · exact answer.symm

theorem power_rigid {p : Equiv.Perm Power} (h : respects p) (hp : productSupport p) : p = 1 := by
  obtain ⟨f,lift⟩ := point_action h
  have eq := centralizer f (supported_points hp lift) (recovered_add h lift)
  apply Equiv.ext; intro S; apply Subtype.ext
  rw [image_action h lift,eq]
  exact Set.image_id S.val

end BooleanAtomGeometry
end

section
namespace BooleanAtomGeometry
open Set ProjectiveSupports AmorphousSymmetries
open scoped Classical

def invariantPowerRel (Q : Power → Power → Prop) : Prop :=
  ∀ g : linear, ∀ S T S' T' : Power,
    g.val '' S.val = S'.val → g.val '' T.val = T'.val → (Q S' T' ↔ Q S T)

theorem inverse_image (g : Equiv.Perm V) {S T : Set V} (h : g '' S = T) : g.symm '' T = S := by
  rw [← h,Set.image_image]
  simp

theorem direct_transport (g : linear) {S T S' T' : Power}
    (hs : g.val '' S.val = S'.val) (ht : g.val '' T.val = T'.val)
    (r : relation S T) : relation S' T' := by
  rcases r with ⟨a,rfl,big,mem⟩ | ⟨rfl,closed⟩
  · change g.val '' ({a} : Set V) = S'.val at hs
    rw [Set.image_singleton] at hs
    refine Or.inl ⟨g.val a,Subtype.ext hs.symm,?_,ht ▸ ⟨a,mem,rfl⟩⟩
    rintro ⟨b,hb⟩
    have inv := inverse_image _ ht
    have eq : T'.val = {b} := (congrArg Subtype.val hb).symm
    rw [eq,Set.image_singleton] at inv
    exact big ⟨g.val.symm b,Subtype.ext inv⟩
  · have same : S'=T' := Subtype.ext (hs.symm.trans ht)
    refine Or.inr ⟨same,?_⟩
    rw [← hs]
    have zero : g.val 0 = 0 := by
      have e := g.property 0 0
      simpa [twice] using e
    refine ⟨⟨0,closed.1,zero⟩,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a+b,closed.2 a ha b hb,g.property a b⟩

theorem relation_internal : invariantPowerRel relation := fun g _ _ _ _ hs ht =>
  ⟨direct_transport g⁻¹ (inverse_image _ hs) (inverse_image _ ht),direct_transport g hs ht⟩

theorem atoms_not_rigid (R : V → V → Prop)
    (internal : ∃ E : Finset V, invariant linear E R) :
    ∃ f : Equiv.Perm V, f ≠ 1 ∧ internalPerm f ∧ ∀ a b, R (f a) (f b) ↔ R a b := by
  obtain ⟨E,inv⟩ := internal
  obtain ⟨p,⟨v,ne⟩,_,_,_,h,supp⟩ := binary_involution atoms_amorphous (fun _ : Fin 1 => R) E
    (fun _ => inv) ∅
  exact ⟨p,fun eq => ne (eq ▸ rfl),supp,h 0⟩

/-- The three clauses hold for this one explicit internal power set and
the full group of additive permutations of countably many Boolean coordinates. -/
theorem descent_counterexample :
    Amorphous linear ∧
    (∀ R : V → V → Prop, (∃ E : Finset V, invariant linear E R) →
      ∃ f : Equiv.Perm V, f ≠ 1 ∧ internalPerm f ∧ ∀ a b, R (f a) (f b) ↔ R a b) ∧
    ∃ Q : Power → Power → Prop, invariantPowerRel Q ∧
      ∀ p : Equiv.Perm Power, productSupport p → (∀ S T, Q (p S) (p T) ↔ Q S T) → p = 1 :=
  ⟨atoms_amorphous,atoms_not_rigid,relation,relation_internal,fun _ hp h => power_rigid h hp⟩

end BooleanAtomGeometry
end

end PowerRigidityModel
