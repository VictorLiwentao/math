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
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Nth

@[expose] public section
noncomputable section
namespace AmorphousFiniteModel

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
namespace AmorphousSymmetries
open Set ProjectiveSupports
open scoped Classical
variable {A : Type*}

/-- The sole splitting principle used below concerns images in the
naturals. An infinite subset of the naturals has its increasing enumeration. -/
def FiniteCofinite (A : Type*) := Infinite A ∧ ∀ S : Set A, S.Finite ∨ Sᶜ.Finite

theorem no_parameters {G : GroupOn A} (am : FiniteCofinite A) : Amorphous G :=
  ⟨am.1,fun S _ => am.2 S⟩

theorem nat_image (am : FiniteCofinite A) (f : A → ℕ) : (range f).Finite := by
  classical
  by_contra inf
  let e := Nat.nth (· ∈ range f)
  have mono : StrictMono e := Nat.nth_strictMono inf
  have hit (i : ℕ) : e i ∈ range f := Nat.nth_mem_of_infinite inf i
  let even := range (fun i : ℕ => e (2*i))
  have evenInf : even.Infinite := Set.infinite_range_of_injective (f := fun i : ℕ => e (2*i))
    (mono.injective.comp (by intro i j h; change 2*i = 2*j at h; omega))
  have oddInf := Set.infinite_range_of_injective (f := fun i : ℕ => e (2*i+1))
    (mono.injective.comp (by intro i j h; change 2*i+1 = 2*j+1 at h; omega))
  rcases am.2 (f ⁻¹' even) with small | small
  · apply evenInf
    apply (small.image f).subset
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := hit (2*i)
    exact ⟨x,⟨i,hx.symm⟩,hx⟩
  · apply oddInf
    apply (small.image f).subset
    rintro _ ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := hit (2*j+1)
    refine ⟨x,?_,hx⟩
    rintro ⟨i,bad⟩
    have := mono.injective (bad.trans hx)
    omega

theorem pure_trim (am : FiniteCofinite A) {n : ℕ} (R : Fin n → A → A → Prop) (F : Finset A) :
    ∃ T : Finset A, F ⊆ T ∧ ∀ j, ∀ x ∉ T, Set.Finite (normal (R j) x) ∧
      {y | normal (R j) y x}.Finite := by
  classical
  haveI := am.1
  have rows (j : Fin n) (x : A) : Set.Finite (normal (R j) x) := by
    by_cases h : Set.Finite (R j x)
    · exact h.subset (fun y hy => by change R j x y; simpa [normal,h] using (show normal (R j) x y from hy))
    · exact ((am.2 _).resolve_left h).subset (fun y hy => by change ¬ R j x y; simpa [normal,h] using (show normal (R j) x y from hy))
  have ex (j : Fin n) : (exceptional (normal (R j))).Finite := by
    let D := normal (R j)
    obtain ⟨d,bound⟩ := (nat_image am (fun x => Set.ncard (D x))).bddAbove
    by_contra inf
    obtain ⟨ys,sub,card⟩ := (show (exceptional D).Infinite from inf).exists_subset_card_eq (d+1)
    have co (y : A) (hy : y ∈ ys) : {x | ¬ D x y}.Finite := (am.2 {x | D x y}).resolve_left (sub hy)
    obtain ⟨x,hx⟩ := (ys.finite_toSet.biUnion co).infinite_compl.nonempty
    have all : (ys : Set A) ⊆ D x := by
      intro y hy
      by_contra no
      exact hx (mem_iUnion₂.mpr ⟨y,hy,no⟩)
    have le := Set.ncard_le_ncard all (rows j x)
    have up := bound (mem_range_self x)
    rw [Set.ncard_coe_finset,card] at le
    omega
  have small := finite_iUnion ex
  refine ⟨F ∪ small.toFinset,Finset.subset_union_left,?_⟩
  intro j x hx
  refine ⟨rows j x,?_⟩
  by_contra nx
  exact hx (Finset.mem_union_right F (small.mem_toFinset.mpr (mem_iUnion.mpr ⟨j,nx⟩)))

def ball (N : A → A → Prop) (x : A) : ℕ → Set A
  | 0 => {x}
  | n+1 => ball N x n ∪ ⋃ y ∈ ball N x n, N y

theorem ball_mono (N : A → A → Prop) (x : A) : Monotone (ball N x) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

theorem finite_ball {N : A → A → Prop} (fin : ∀ x, Set.Finite (N x)) (x : A) (n : ℕ) :
    (ball N x n).Finite := by
  induction n with
  | zero => exact finite_singleton x
  | succ n ih => exact ih.union (ih.biUnion (fun y _ => fin y))

theorem distances {N : A → A → Prop} (sym : ∀ {x y}, N x y → N y x)
    {x z : A} (p : Reach N x z) : ∀ a, (∃ n, x ∈ ball N a n) ↔ (∃ n, z ∈ ball N a n) := by
  have step {u v a : A} (edge : N u v) : (∃ n, u ∈ ball N a n) → (∃ n, v ∈ ball N a n) := by
    rintro ⟨n,hn⟩
    exact ⟨n+1,Or.inr (mem_iUnion₂.mpr ⟨u,hn,edge⟩)⟩
  induction p with
  | rel a b e => exact fun _ => ⟨step e,step (sym e)⟩
  | refl => exact fun _ => Iff.rfl
  | symm _ _ _ ih => exact fun a => (ih a).symm
  | trans _ _ _ _ _ ih ik => exact fun a => (ih a).trans (ik a)

theorem intrinsic_component_finite (am : FiniteCofinite A) {N : A → A → Prop}
    (fin : ∀ x, Set.Finite (N x)) (sym : ∀ {x y}, N x y → N y x) (x : A) :
    (component N x).Finite := by
  let d (a : A) := if h : ∃ n, a ∈ ball N x n then Nat.find h else 0
  obtain ⟨k,hk⟩ := (nat_image am d).bddAbove
  apply (finite_ball fin x k).subset
  intro a ha
  have hit := (distances sym ha x).mp ⟨0,rfl⟩
  have le := hk (mem_range_self a)
  change d a ≤ k at le
  simp only [d,dif_pos hit] at le
  exact ball_mono N x le (Nat.find_spec hit)

abbrev Table (B : Type*) := (k : ℕ) × (Fin k → Fin k → B)

def presents {B : Type*} [Encodable B] (paint : A → A → B) (C : Set A) (n : ℕ) :=
  ∃ (k : ℕ) (u : C ≃ Fin k),
    Encodable.encode (⟨k,fun i j => paint (u.symm i) (u.symm j)⟩ : Table B) = n

theorem finite_presents {B : Type*} [Encodable B] (paint : A → A → B) {C : Set A}
    (fin : C.Finite) : ∃ n, presents paint C n := by
  letI := fin.fintype
  exact ⟨_,_,Fintype.equivFin C,rfl⟩

theorem decode_iso {B : Type*} [Encodable B] {paint : A → A → B} {C D : Set A} {n : ℕ}
    (c : presents paint C n) (d : presents paint D n) :
    ∃ u : C ≃ D, ∀ i j : C, paint (u i) (u j) = paint i j := by
  obtain ⟨k,u,hu⟩ := c; obtain ⟨l,v,hv⟩ := d
  have eq := Encodable.encode_injective (hu.trans hv.symm)
  obtain rfl : l=k := (congrArg Sigma.fst eq).symm
  have same := sigma_mk_injective eq
  refine ⟨u.trans v.symm,fun i j => ?_⟩
  simpa using (congrFun (congrFun same (u i)) (u j)).symm

theorem duplicate {B : Type*} [Encodable B] (am : FiniteCofinite A) (C : A → Set A)
    (fin : ∀ x, (C x).Finite) (paint : A → A → B) (T : Finset A) :
    ∃ x ∉ T, ∃ y ∉ T, y ∉ C x ∧ ∃ u : C x ≃ C y, ∀ i j : C x, paint (u i) (u j) = paint i j := by
  classical
  haveI := am.1
  let code (x : A) := Nat.find (finite_presents paint (fin x))
  have small := nat_image am code
  haveI := small.to_subtype
  let index (x : A) : range code := ⟨code x,mem_range_self x⟩
  obtain ⟨z,fiber⟩ := Finite.exists_infinite_fiber index
  have large : (index ⁻¹' {z}).Infinite := Set.infinite_coe_iff.mp fiber
  obtain ⟨x,hx,ox⟩ := (large.sdiff T.finite_toSet).nonempty
  obtain ⟨y,hy,out⟩ := (large.sdiff (T.finite_toSet.union (fin x))).nonempty
  have key : code x = code y := congrArg Subtype.val ((show index x = z from hx).trans (show index y = z from hy).symm)
  exact ⟨x,ox,y,fun mem => out (Or.inl mem),fun mem => out (Or.inr mem),
    decode_iso (n := code x) (Nat.find_spec (finite_presents paint (fin x))) (by rw [key]; exact Nat.find_spec (finite_presents paint (fin y)))⟩

end AmorphousSymmetries
end

section
namespace AmorphousSymmetries
open Set
open scoped Classical
variable {A B : Type*} {N : A → A → Prop}

theorem membership_transfer {x a b : A} (path : Reach N a b) : a ∈ component N x ↔ b ∈ component N x :=
  ⟨fun h => .trans _ _ _ h path,fun h => .trans _ _ _ h (.symm _ _ path)⟩

theorem avoids_marked {T : Finset A} (outside : ∀ a b, N a b → a ∉ T ∧ b ∉ T)
    {x y : A} (r : Reach N x y) : x ∈ T ↔ y ∈ T := by
  induction r with
  | rel a b e => exact ⟨fun h => False.elim ((outside a b e).1 h),fun h => False.elim ((outside a b e).2 h)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem swap_finite (am : FiniteCofinite A) (N : A → A → Prop) (fin : ∀ x, Set.Finite (N x))
    (sym : ∀ {a b}, N a b → N b a) (T : Finset A) (outside : ∀ a b, N a b → a ∉ T ∧ b ∉ T)
    [Encodable B] (paint : A → A → B) :
    ∃ p : Equiv.Perm A, (∃ x, p x ≠ x) ∧ (∀ a, p (p a) = a) ∧
      (∀ a ∈ T, p a = a) ∧ {a | p a ≠ a}.Finite ∧
      ∀ a b, Reach N a b → paint (p a) (p b) = paint a b := by
  classical
  have fc := intrinsic_component_finite am fin sym
  obtain ⟨x,hx,y,hy,apart,u,iso⟩ := duplicate am (component N) fc paint T
  let C := component N x
  let D := component N y
  have dis {a : A} (c : a ∈ C) (d : a ∈ D) := apart ((membership_transfer (.symm _ _ d)).mp c)
  let f (a : A) := if c : a ∈ C then (u ⟨a,c⟩).val else if d : a ∈ D then (u.symm ⟨a,d⟩).val else a
  have onC (a : C) : f a = u a := by simp [f,a.property]
  have onD (a : D) : f a = u.symm a := by
    have nc : a.val ∉ C := fun c => dis c a.property
    simp [f,a.property,nc]
  have rest {a : A} (c : a ∉ C) (d : a ∉ D) : f a = a := by simp [f,c,d]
  have sq (a : A) : f (f a) = a := by
    by_cases ca : a ∈ C
    · let v : C := ⟨a,ca⟩
      exact (congrArg f (onC v)).trans ((onD (u v)).trans (congrArg Subtype.val (u.symm_apply_apply v)))
    by_cases da : a ∈ D
    · let v : D := ⟨a,da⟩
      exact (congrArg f (onD v)).trans ((onC (u.symm v)).trans (congrArg Subtype.val (u.apply_symm_apply v)))
    · simp [rest ca da]
  let p : Equiv.Perm A := ⟨f,f,sq,sq⟩
  have fixed (a : A) (ha : a ∈ T) : f a = a := rest (fun ca => hx ((avoids_marked outside ca).mpr ha))
    (fun da => hy ((avoids_marked outside da).mpr ha))
  refine ⟨p,⟨x,?_⟩,sq,fixed,((fc x).union (fc y)).subset ?_,?_⟩
  · let v : C := ⟨x,.refl _⟩
    intro eq
    have d : f x ∈ D := (onC v).symm ▸ (u v).property
    exact dis (.refl _) (eq ▸ d)
  · intro a ha
    by_contra none
    exact ha (rest (fun c => none (Or.inl c)) (fun d => none (Or.inr d)))
  · intro a b r
    change paint (f a) (f b) = _
    have cb : a ∈ C ↔ b ∈ C := membership_transfer r
    have db : a ∈ D ↔ b ∈ D := membership_transfer r
    by_cases c : a ∈ C
    · let z : C := ⟨a,c⟩
      let w : C := ⟨b,cb.mp c⟩
      exact (congrArg₂ paint (onC z) (onC w)).trans (iso z w)
    by_cases d : a ∈ D
    · let z : D := ⟨a,d⟩
      let w : D := ⟨b,db.mp d⟩
      have eq := (iso (u.symm z) (u.symm w)).symm
      exact (congrArg₂ paint (onD z) (onD w)).trans (by simpa using eq)
    · rw [rest c d,rest (fun h => c (cb.mpr h)) (fun h => d (db.mpr h))]

end AmorphousSymmetries
end

section
namespace AmorphousSymmetries
open Set ProjectiveSupports
open scoped Classical
variable {A : Type*}

abbrev Palette (n t : ℕ) :=
  (Fin n → Bool) × (Fin n → Fin t → Bool) × (Fin n → Fin t → Bool) × (Fin n → Bool)

/-- Intrinsic version for an arbitrary amorphous set. The finite component
presentations are coded by natural numbers, and their least codes are
independent of any simultaneous choice of enumerations. -/
theorem binary_amorphous (am : FiniteCofinite A) {n : ℕ} (R : Fin n → A → A → Prop)
    (F : Finset A) : ∃ p : Equiv.Perm A, (∃ x, p x ≠ x) ∧ (∀ a, p (p a) = a) ∧
      (∀ a ∈ F, p a = a) ∧ {a | p a ≠ a}.Finite ∧ ∀ j a b, R j (p a) (p b) ↔ R j a b := by
  classical
  obtain ⟨T,inc,degrees⟩ := pure_trim am R F
  let N (a b : A) := a ∉ T ∧ b ∉ T ∧ ∃ i, normal (R i) a b ∨ normal (R i) b a
  have finiteN (a : A) : Set.Finite (N a) := by
    by_cases ha : a ∈ T
    · exact finite_empty.subset (fun b e => (e.1 ha).elim)
    · apply (finite_iUnion (fun j => ((degrees j a ha).1).union ((degrees j a ha).2))).subset
      rintro b ⟨_,_,j,edge⟩
      exact mem_iUnion.mpr ⟨j,edge⟩
  have sym {a b : A} (r : N a b) : N b a := by
    obtain ⟨ha,hb,j,e⟩ := r
    exact ⟨hb,ha,j,e.symm⟩
  let θ := Fintype.equivFin T
  let paint (a b : A) : Palette n (Fintype.card T) :=
    (fun j => decide (Set.Finite (R j a)),fun j t => decide (R j a (θ.symm t).val),
      fun j t => decide (R j (θ.symm t).val a),fun j => decide (R j a b))
  obtain ⟨p,ne,sq,fix,small,pres⟩ := swap_finite am N finiteN sym T (fun _ _ e => ⟨e.1,e.2.1⟩) paint
  have diag (a : A) := pres a a (.refl _)
  have marker (j : Fin n) (a : A) : Set.Finite (R j (p a)) ↔ Set.Finite (R j a) :=
    decide_eq_decide.mp (congrFun (congrArg Prod.fst (diag a)) j)
  have endpoint (j : Fin n) (a : A) (z : T) :
      (R j (p a) z ↔ R j a z) ∧ (R j z (p a) ↔ R j z a) := by
    have fst := congrFun (congrFun (congrArg (fun r : Palette n (Fintype.card T) => r.2.1) (diag a)) j) (θ z)
    have snd := congrFun (congrFun (congrArg (fun r : Palette n (Fintype.card T) => r.2.2.1) (diag a)) j) (θ z)
    simp only [paint,Equiv.symm_apply_apply] at fst snd
    exact ⟨decide_eq_decide.mp fst,decide_eq_decide.mp snd⟩
  have normal' (j : Fin n) (a b : A) (r : R j (p a) (p b) ↔ R j a b) :
      normal (R j) (p a) (p b) ↔ normal (R j) a b := by
    by_cases f : Set.Finite (R j a) <;> simp [normal,marker j a,f,r]
  have forward (j : Fin n) (a b : A) (e : normal (R j) a b) : normal (R j) (p a) (p b) := by
    apply (normal' j a b ?_).mpr e
    by_cases ha : a ∈ T
    · rw [fix a ha]; exact (endpoint j b ⟨a,ha⟩).2
    by_cases hb : b ∈ T
    · rw [fix b hb]; exact (endpoint j a ⟨b,hb⟩).1
    have pair := pres a b (.rel _ _ ⟨ha,hb,j,Or.inl e⟩)
    exact decide_eq_decide.mp (congrFun (congrArg (fun r : Palette n (Fintype.card T) => r.2.2.2) pair) j)
  refine ⟨p,ne,sq,fun a ha => fix _ (inc ha),small,?_⟩
  intro j a b
  have niff : normal (R j) (p a) (p b) ↔ normal (R j) a b :=
    ⟨fun e => by simpa only [sq] using forward j (p a) (p b) e,forward j a b⟩
  by_cases fin : Set.Finite (R j a)
  · simpa [normal,marker,fin] using niff
  · apply not_iff_not.mp
    simpa [normal,marker,fin] using niff

/-- Howard–Tachtsis's rigidity problem for finite unary and binary
languages. Any finite set can simultaneously be included in the fixed set. -/
theorem finite_language_amorphous (am : FiniteCofinite A) {m n : ℕ}
    (U : Fin m → A → Prop) (R : Fin n → A → A → Prop) (F : Finset A) :
    ∃ p : Equiv.Perm A, (∃ x, p x ≠ x) ∧ (∀ a, p (p a) = a) ∧
      (∀ a ∈ F, p a = a) ∧ {a | p a ≠ a}.Finite ∧
      (∀ i x, U i (p x) ↔ U i x) ∧ (∀ j a b, R j (p a) (p b) ↔ R j a b) := by
  let S : Fin (m+n) → A → A → Prop := Fin.addCases (fun i a _ => U i a) R
  obtain ⟨p,ne,sq,fix,sm,pres⟩ := binary_amorphous am S F
  exact ⟨p,ne,sq,fix,sm,fun i x => by simpa [S] using pres (Fin.castAdd n i) x x,
    fun j x y => by simpa [S] using pres (Fin.natAdd m j) x y⟩

end AmorphousSymmetries
end

end AmorphousFiniteModel
