module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

noncomputable section
namespace DenseFrucht

open Set Equiv

variable {A : Type u}

def Fixes (s : Finset A) (g : Perm A) : Prop := ∀ x ∈ s, g x = x

/-- Two permutations agree off a finite set, with the exception set explicitly
quantified rather than picked once for a family. -/
def Near (f g : Perm A) : Prop := ∃ s : Finset A, ∀ x ∉ s, f x=g x

theorem near_refl (f : Perm A) : Near f f := ⟨∅,fun _ _ => rfl⟩
theorem near_symm {f g : Perm A} : Near f g → Near g f :=
  fun ⟨s,h⟩ => ⟨s,fun x hx => (h x hx).symm⟩

theorem near_trans {f g h : Perm A} (hf : Near f g) (hh : Near g h) : Near f h := by
  classical
  obtain ⟨s,hs⟩ := hf; obtain ⟨t,ht⟩ := hh
  exact ⟨s∪t,fun i hi => (hs _ (fun m => hi (Finset.mem_union_left _ m))).trans
    (ht _ (fun m => hi (Finset.mem_union_right _ m)))⟩

theorem near_mul {f g p q : Perm A} (hf : Near f g) (hp : Near p q) : Near (f*p) (g*q) := by
  classical
  obtain ⟨s,hs⟩ := hf; obtain ⟨t,ht⟩ := hp
  refine ⟨s.image q.symm ∪ t,?_⟩
  intro x hx
  have h₁ : x ∉ t := fun m => hx (Finset.mem_union_right _ m)
  have h₂ : q x ∉ s := fun m => hx (Finset.mem_union_left _ (Finset.mem_image.2 ⟨q x,m,q.symm_apply_apply x⟩))
  exact (congrArg f (ht x h₁)).trans (hs _ h₂)

theorem near_inv {f g : Perm A} (h : Near f g) : Near f⁻¹ g⁻¹ := by
  classical
  obtain ⟨s,hs⟩ := h
  refine ⟨s.image g,fun x hx => ?_⟩
  have hg : g.symm x ∉ s := fun m => hx (Finset.mem_image.2 ⟨g.symm x,m,g.apply_symm_apply x⟩)
  apply f.injective
  change f (f.symm x) = f (g.symm x)
  rw [f.apply_symm_apply,hs _ hg,g.apply_symm_apply]

/-- Any finite prescription from one total permutation can be put into another
using only finitely many transpositions. -/
theorem finite_patch (s : Finset A) (p g : Perm A) : ∃ h : Perm A, (∀ x ∈ s, h x = g x) ∧ Near h p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p,fun _ m => (Finset.notMem_empty _ m).elim,near_refl _⟩
  | @insert a s fresh ih =>
    obtain ⟨f,agree,close⟩ := ih
    let τ := Equiv.swap (f a) (g a)
    refine ⟨τ*f,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | inS
      · exact Equiv.swap_apply_left ..
      · have ne₁ : f x ≠ f a := fun eq => fresh (f.injective eq ▸ inS)
        have ne₂ : f x ≠ g a := fun eq => fresh (g.injective ((agree x inS).symm.trans eq) ▸ inS)
        change τ (f x) = g x
        exact (Equiv.swap_apply_of_ne_of_ne ne₁ ne₂).trans (agree x inS)
    · have almost : Near τ 1 := by
        refine ⟨{f a,g a},fun z hz => ?_⟩
        apply Equiv.swap_apply_of_ne_of_ne <;> intro eq <;> exact hz (by simp [eq])
      simpa using near_mul almost close

def Dense (D : Subgroup (Perm A)) : Prop := ∀ (s : Finset A) (g : Perm A),
  ∃ d ∈ D, ∀ x ∈ s, d x=g x

/-- A permutation graph is supported under conjugation by the presenting
group exactly when all elements of a pointwise stabilizer commute with it. -/
def Internal (D : Subgroup (Perm A)) (f : Perm A) : Prop := ∃ s : Finset A,
  ∀ g ∈ D, Fixes s g → Commute g f

/-- Finite agreement transports permutation-graph supports to the full
symmetric group, by testing a conjugacy equation at x and f x together. -/
theorem internal_iff_top {D : Subgroup (Perm A)} (d : Dense D) (f : Perm A) :
    Internal D f ↔ Internal ⊤ f := by
  classical
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun g _ hg => Equiv.ext (fun x => ?_)⟩
    obtain ⟨k,hk,ag⟩ := d (s∪{x,f x}) g
    have z := h k hk (fun a ha => (ag a (Finset.mem_union_left _ ha)).trans (hg a ha))
    have x' := ag x (by simp)
    have fx := ag (f x) (by simp)
    change g (f x) = f (g x)
    exact fx.symm.trans ((congrArg (fun k : Perm A => k x) z.eq).trans (congrArg f x'))
  · exact fun ⟨s,h⟩ => ⟨s,fun g _ => h g trivial⟩

/-- On infinitely many atoms every internally supported permutation has only
finitely many moved atoms. A swap fixing its alleged image detects any moved
point outside the support. -/
theorem internal_finitary [Infinite A] {D : Subgroup (Perm A)} (d : Dense D) (f : Perm A)
    (h : Internal D f) : Near f 1 := by
  classical
  obtain ⟨s,fix⟩ := (internal_iff_top d f).mp h
  refine ⟨s,fun x hx => ?_⟩
  by_contra ne
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (s∪{x,f x})
  have zs : z∉s := fun m => hz (Finset.mem_union_left _ m)
  have zx : z≠x := fun e => hz (by simp [e])
  have zf : z≠f x := fun e => hz (by simp [e])
  let τ := Equiv.swap x z
  have hs : Fixes s τ := fun a ha => Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ ha)) (fun e => zs (e ▸ ha))
  have comm := congrArg (fun g : Perm A => g x) (fix τ trivial hs).eq
  change τ (f x) = f (τ x) at comm
  rw [show τ (f x) = f x from Equiv.swap_apply_of_ne_of_ne ne (Ne.symm zf),show τ x=z from Equiv.swap_apply_left ..] at comm
  exact zx (f.injective comm).symm

end DenseFrucht

namespace DenseFrucht

open Set Equiv

/-- A specific ground countably infinite atom set. -/
abbrev Atom := FreeGroup ℕ

instance atom_countable : Countable Atom := (FreeGroup.toWord_injective (α := ℕ)).countable
instance atom_infinite : Infinite Atom := Infinite.of_injective _ FreeGroup.of_injective

/-- Finite requirements are the finite fragments of actual permutations,
specified by their graphs, so there are only countably many requirements. -/
abbrev Req := {b : Finset (Atom × Atom) // ∃ g : Perm Atom, ∀ q∈b, g q.1=q.2}

instance req_countable : Countable Req :=
  (Subtype.val_injective : Function.Injective (fun r : Req => r.val)).countable

def emptyReq : Req := ⟨∅,1,fun _ h => (Finset.notMem_empty _ h).elim⟩

def schedule : ℕ → Req := (@exists_surjective_nat Req ⟨emptyReq⟩ inferInstance).choose

theorem schedule_onto : Function.Surjective schedule := (@exists_surjective_nat Req ⟨emptyReq⟩ inferInstance).choose_spec

def regular : Atom →* Perm Atom := MulAction.toPermHom Atom Atom

theorem realizing (n : ℕ) : ∃ f : Perm Atom, (∀ q∈(schedule n).val, f q.1=q.2) ∧ Near f (regular (FreeGroup.of n)) := by
  classical
  obtain ⟨p,spec⟩ := (schedule n).property
  obtain ⟨f,h,close⟩ := finite_patch ((schedule n).val.image Prod.fst) (regular (FreeGroup.of n)) p
  exact ⟨f,fun q hq => (h _ (Finset.mem_image.2 ⟨q,hq,rfl⟩)).trans (spec q hq),close⟩

/-- Each generator is a finite perturbation of its regular left translation
chosen to meet the corresponding density requirement. -/
def generator (n : ℕ) : Perm Atom := (realizing n).choose

def action : Atom →* Perm Atom := FreeGroup.lift generator

theorem action_near (a : Atom) : Near (action a) (regular a) := by
  induction a using FreeGroup.induction_on with
  | one => rw [map_one,map_one]; exact near_refl _
  | of n => exact (realizing n).choose_spec.2
  | inv_of _ ih => simpa only [map_inv] using near_inv ih
  | mul _ _ i j => simpa only [map_mul] using near_mul i j

theorem regular_near_injective {a b : Atom} (h : Near (regular a) (regular b)) : a=b := by
  obtain ⟨s,ag⟩ := h
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset s
  exact mul_right_cancel (show a*x = b*x from ag x hx)

theorem action_faithful : Function.Injective action := by
  intro a b eq
  exact regular_near_injective (near_trans (near_symm (action_near a)) (eq ▸ action_near b))

theorem action_dense : Dense action.range := by
  classical
  intro s g
  let bits := s.image (fun x => (x,g x))
  let req : Req := ⟨bits,g,by rintro _ h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h; rfl⟩
  obtain ⟨n,eq⟩ := schedule_onto req
  refine ⟨action (FreeGroup.of n),⟨_,rfl⟩,fun x hx => ?_⟩
  have inBits : (x,g x)∈(schedule n).val := eq ▸ (Finset.mem_image.2 ⟨x,hx,rfl⟩ : (x,g x)∈bits)
  exact (realizing n).choose_spec.1 _ inBits

theorem internal_in_range {f : Perm Atom} (hf : f ∈ action.range) (internal : Internal action.range f) : f=1 := by
  obtain ⟨a,rfl⟩ := hf
  have near := near_trans (near_symm (action_near a)) (internal_finitary action_dense _ internal)
  have eq : a=1 := regular_near_injective (by simpa only [map_one] using near)
  rw [eq,map_one]

/-- The free subgroup obtained from the patched regular representation is dense
in the full symmetric group and has no nonidentity internal permutations in its
own finite-support presentation. -/
theorem free_dense_presentation : ∃ φ : FreeGroup ℕ →* Perm Atom,
    Function.Injective φ ∧ Dense φ.range ∧ ∀ f ∈ φ.range, Internal φ.range f → f=1 :=
  ⟨action,action_faithful,action_dense,fun _ => internal_in_range⟩

end DenseFrucht

namespace DenseFrucht

open Set Equiv

/-- A material hierarchy with atoms and the usual recursive action of every
atom permutation. Set extensionality applies away from atoms. -/
structure Hierarchy (A : Type u) (X : Type v) [MulAction (Perm A) X] where
  atom : A → X
  equivariant : ∀ (g : Perm A) a, g • atom a = atom (g a)
  mem : X → X → Prop
  mem_smul : ∀ (g : Perm A) a b, mem (g • a) (g • b) ↔ mem a b
  ext : ∀ {a b}, (¬∃ i, atom i = a) → (¬∃ i, atom i = b) → (∀ x, mem x a ↔ mem x b) → a=b

variable {A : Type u} {X : Type v} [MulAction (Perm A) X] (M : Hierarchy A X)

def Supported (D : Subgroup (Perm A)) (x : X) : Prop :=
  ∃ s : Finset A, ∀ g ∈ D, Fixes s g → g • x = x

/-- The hereditarily symmetric subuniverse, formed recursively over atoms. -/
inductive Hereditary (D : Subgroup (Perm A)) : X → Prop
  | intro (x : X) (support : Supported D x) (members : ∀ y, M.mem y x → Hereditary D y) : Hereditary D x

theorem own_support {D : Subgroup (Perm A)} {x : X} (h : Hereditary M D x) : Supported D x := by
  cases h with | intro _ h _ => exact h

private theorem transfer_support {D : Subgroup (Perm A)} (dense : Dense D) (x : X)
    (weak : Supported D x) (strong : ∀ y, M.mem y x → Supported (⊤ : Subgroup (Perm A)) y) :
    Supported (⊤ : Subgroup (Perm A)) x := by
  classical
  by_cases isAtom : ∃ a, M.atom a = x
  · obtain ⟨a,rfl⟩ := isAtom
    exact ⟨{a},fun g _ hg => (M.equivariant g a).trans (congrArg M.atom (hg a (by simp)))⟩
  obtain ⟨s,fixed⟩ := weak
  have forward (g : Perm A) (hg : Fixes s g) (y : X) (hy : M.mem y x) : M.mem (g • y) x := by
    obtain ⟨t,ft⟩ := strong y hy
    obtain ⟨d,hd,agree⟩ := dense (s∪t) g
    have fs : Fixes s d := fun z hz => (agree z (Finset.mem_union_left _ hz)).trans (hg z hz)
    have gt : Fixes t (d⁻¹*g) := by
      intro z hz
      change d.symm (g z) = z
      rw [← agree z (Finset.mem_union_right _ hz),d.symm_apply_apply]
    have ey : g • y = d • y := by
      have e := ft (d⁻¹*g) trivial gt
      rw [mul_smul] at e
      exact inv_smul_eq_iff.mp e
    have belongs := (M.mem_smul d y x).mpr hy
    rwa [fixed d hd fs,← ey] at belongs
  refine ⟨s,fun g _ hg => ?_⟩
  have set' : ¬∃ i, M.atom i = g • x := by
    rintro ⟨i,hi⟩
    apply isAtom
    refine ⟨g.symm i,?_⟩
    rw [← show g⁻¹ • M.atom i = M.atom (g.symm i) from M.equivariant _ _,hi,inv_smul_smul]
  apply M.ext set' isAtom
  intro y
  have invFix : Fixes s g⁻¹ := by
    intro z hz; exact g.symm_apply_eq.mpr (hg z hz).symm
  constructor
  · intro hy
    have m : M.mem (g⁻¹ • y) x := by
      simpa only [inv_smul_smul] using (M.mem_smul g⁻¹ y (g • x)).mpr hy
    simpa only [smul_inv_smul] using forward g hg (g⁻¹ • y) m
  · intro hy
    have m := forward g⁻¹ invFix y hy
    simpa only [smul_inv_smul] using (M.mem_smul g (g⁻¹ • y) x).mpr m

/-- Dense subgroups give exactly the same hereditarily symmetric sets for
finite supports. The proof chooses an approximating group element on the
union of the parent and member supports at each use. -/
theorem same_model {D : Subgroup (Perm A)} (dense : Dense D) (x : X) :
    Hereditary M D x ↔ Hereditary M ⊤ x := by
  constructor
  · intro h
    induction h with
    | intro x sup _ ih => exact .intro x (transfer_support M dense x sup (fun y hy => own_support M (ih y hy))) ih
  · intro h
    induction h with
    | intro x sup _ ih =>
      obtain ⟨s,fix⟩ := sup
      exact .intro x ⟨s,fun g _ => fix g trivial⟩ ih

end DenseFrucht

namespace DenseFrucht

open Set Equiv

/-- The six-element row group, with two transpositions having no nontrivial
joint centralizer. -/
abbrev Palette := Perm (Fin 3)

def left : Palette := Equiv.swap 0 1
def right : Palette := Equiv.swap 1 2

theorem left_ne_one : left ≠ 1 := by
  intro eq
  have h := congrArg (fun f : Palette => f 0) eq
  change Equiv.swap 0 1 (0 : Fin 3) = 0 at h
  rw [Equiv.swap_apply_left] at h
  exact (by decide : (1:Fin 3) ≠0) h

theorem joint_trivial (f : Palette) (a : Commute f left) (b : Commute f right) : f=1 := by
  have zero : f 0=0 := by
    have eq := congrArg (fun g : Palette => g 0) b.eq
    change f (right 0) = right (f 0) at eq
    have fixed : right 0=0 := by decide
    rw [fixed] at eq
    generalize z : f 0 = q at eq ⊢
    fin_cases q <;> first | rfl | (exfalso; revert eq; decide)
  have two : f 2=2 := by
    have eq := congrArg (fun g : Palette => g 2) a.eq
    change f (left 2) = left (f 2) at eq
    have fixed : left 2=2 := by decide
    rw [fixed] at eq
    generalize z : f 2 = q at eq ⊢
    fin_cases q <;> first | rfl | (exfalso; revert eq; decide)
  have one : f 1=1 := by
    have eq := congrArg (fun g : Palette => g 0) a.eq
    change f (left 0) = left (f 0) at eq
    rw [zero] at eq
    simpa [left] using eq
  apply Equiv.ext
  intro i; fin_cases i <;> assumption

/-- The internal witness group. Its elements are functions on the atoms that
are constant away from a finite set. Products and inverses are pointwise. -/
def codes (A : Type u) : Subgroup (A → Palette) where
  carrier := {f | ∃ (s : Finset A) (p : Palette), ∀ i∉s, f i=p}
  one_mem' := ⟨∅,1,fun _ _ => rfl⟩
  mul_mem' {f g} hf hg := by
    classical
    obtain ⟨s,a,ha⟩ := hf; obtain ⟨t,b,hb⟩ := hg
    exact ⟨s∪t,a*b,fun i hi => congrArg₂ (·*·) (ha i (fun h => hi (Finset.mem_union_left _ h)))
      (hb i (fun h => hi (Finset.mem_union_right _ h)))⟩
  inv_mem' {f} hf := by
    obtain ⟨s,a,ha⟩ := hf; exact ⟨s,a⁻¹,fun i hi => congrArg Inv.inv (ha i hi)⟩

variable {A : Type u}

def constant (p : Palette) : codes A := ⟨fun _ => p,∅,p,fun _ _ => rfl⟩

theorem codes_centralizer (c : codes A) (l : Commute c (constant left)) (r : Commute c (constant right)) : c=1 := by
  apply Subtype.ext
  funext i
  exact joint_trivial (c.val i) (congrArg (fun x : codes A => x.val i) l.eq)
    (congrArg (fun x : codes A => x.val i) r.eq)

def spike [DecidableEq A] (a : A) : codes A :=
  ⟨fun i => if i=a then left else 1,{a},1,by intro i h; simp_all⟩

theorem spike_inj [DecidableEq A] : Function.Injective (@spike A _) := by
  intro a b eq
  by_contra ne
  apply left_ne_one
  have h := congrArg (fun c : codes A => c.val a) eq
  simpa [spike,ne] using h

def rename (g : Perm A) (c : codes A) : codes A := by
  classical
  refine ⟨fun i => c.val (g.symm i),?_⟩
  obtain ⟨s,p,h⟩ := c.property
  exact ⟨s.image g,p,fun i hi => h _ (fun m => hi (Finset.mem_image.2 ⟨_,m,g.apply_symm_apply i⟩))⟩

theorem rename_mul (g h : Perm A) (c : codes A) : rename (g*h) c = rename g (rename h c) := rfl

theorem rename_one (c : codes A) : rename 1 c=c := rfl

def renameEquiv (g : Perm A) : codes A ≃* codes A where
  toFun := rename g
  invFun := rename g.symm
  left_inv c := Subtype.ext (funext (fun i => congrArg c.val (g.symm_apply_apply i)))
  right_inv c := Subtype.ext (funext (fun i => congrArg c.val (g.apply_symm_apply i)))
  map_mul' _ _ := rfl

theorem rename_constant (g : Perm A) (p : Palette) : rename g (constant p) = constant p := rfl

theorem rename_spike [DecidableEq A] (g : Perm A) (a : A) : rename g (spike a) = spike (g a) := by
  apply Subtype.ext
  funext i
  change (if g.symm i=a then _ else _) = if i=g a then _ else _
  by_cases h : i=g a
  · simp [h]
  · have inv : g.symm i ≠ a := fun eq => h (g.symm_apply_eq.mp eq)
    simp [h,inv]

/-- Every group element is a symmetric object, and fixing the finite exception
set pointwise fixes the whole function. -/
theorem supported_code (c : codes A) : ∃ s : Finset A, ∀ g : Perm A, Fixes s g → rename g c=c := by
  obtain ⟨s,p,agree⟩ := c.property
  refine ⟨s,fun g fix => Subtype.ext (funext (fun i => ?_))⟩
  change c.val (g.symm i) = c.val i
  by_cases hi : i∈s
  · rw [show g.symm i=i from g.symm_apply_eq.mpr (fix i hi).symm]
  · have inv : g.symm i∉s := by
      intro h
      have e := (fix _ h).symm.trans (g.apply_symm_apply i)
      exact hi (e ▸ h)
    exact (agree _ inv).trans (agree _ hi).symm

end DenseFrucht

namespace DenseFrucht

open Equiv Set

variable {A : Type u} {V : Type v}

/-- A named instance keeps the subgroup monoid structure identical in the
standalone reference and in the separate modules of the construction. -/
theorem permSubmonoid (A : Type*) : SubmonoidClass (Subgroup (Perm A)) (Perm A) := inferInstance

attribute [local instance 2000] permSubmonoid

/-- The pointwise stabilizer of the finite context in the presenting group. -/
def context (D : Subgroup (Perm A)) (E : Finset A) : Subgroup (Perm A) where
  carrier := {g | g∈D ∧ Fixes E g}
  one_mem' := ⟨D.one_mem,fun _ _ => rfl⟩
  mul_mem' {a _} ha hb := ⟨D.mul_mem ha.1 hb.1,fun i hi =>
    (congrArg a (hb.2 i hi)).trans (ha.2 i hi)⟩
  inv_mem' {a} ha := ⟨D.inv_mem ha.1,fun i hi => a.symm_apply_eq.mpr (ha.2 i hi).symm⟩

def forget {D : Subgroup (Perm A)} {E : Finset A} (g : context D E) : context ⊤ E :=
  ⟨g.val,trivial,g.property.2⟩

theorem approximate {D : Subgroup (Perm A)} (dense : Dense D) (E : Finset A) (g : context ⊤ E) (s : Finset A) :
    ∃ d : context D E, ∀ i∈s, d.val i = g.val i := by
  classical
  obtain ⟨d,hd,ag⟩ := dense (E∪s) g.val
  exact ⟨⟨d,hd,fun i hi => (ag _ (Finset.mem_union_left _ hi)).trans (g.property.2 i hi)⟩,
    fun i hi => ag i (Finset.mem_union_right _ hi)⟩

variable {D : Subgroup (Perm A)} {E : Finset A} (α : context D E →* Perm V)

def At (v : V) (s : Finset A) : Prop := ∀ d : context D E, Fixes s d.val → α d v=v
def Smooth : Prop := ∀ v : V, ∃ s : Finset A, At α v s

private theorem agree_point {v : V} {s : Finset A} (support : At α v s) (g h : context D E)
    (agree : ∀ i∈s, g.val i=h.val i) : α g v=α h v := by
  have eq := support (h⁻¹*g) (fun i hi => by change h.val.symm (g.val i) = i; rw [agree i hi,h.val.symm_apply_apply])
  change α (h⁻¹*g) v = v at eq
  rw [map_mul,map_inv] at eq
  exact (α h).symm_apply_eq.mp eq

variable (dense : Dense D) (smooth : Smooth α)

/-- Extend an action on a supported vertex by finite approximation on a support
of that vertex. The following lemma proves independence of all chosen supports. -/
def value (g : context ⊤ E) (v : V) : V := α (approximate dense E g (smooth v).choose).choose v

theorem value_agrees (g : context ⊤ E) (v : V) (s : Finset A) (support : At α v s) (d : context D E)
    (ag : ∀ i∈s,d.val i=g.val i) : value α dense smooth g v = α d v := by
  classical
  let t := (smooth v).choose
  let b := (approximate dense E g t).choose
  have bt := (approximate dense E g t).choose_spec
  obtain ⟨q,hq⟩ := approximate dense E g (t∪s)
  have a : α b v=α q v := agree_point α (smooth v).choose_spec b q
    (fun i hi => (bt i hi).trans (hq i (Finset.mem_union_left _ hi)).symm)
  exact a.trans (agree_point α support q d (fun i hi => (hq i (Finset.mem_union_right _ hi)).trans (ag i hi).symm))

theorem value_one (v : V) : value α dense smooth 1 v=v := by
  have eq := value_agrees α dense smooth 1 v _ (smooth v).choose_spec 1 (fun _ _ => rfl)
  simpa using eq

theorem value_mul (g h : context ⊤ E) (v : V) :
    value α dense smooth (g*h) v = value α dense smooth g (value α dense smooth h v) := by
  classical
  let t := (smooth v).choose
  obtain ⟨d,hd⟩ := approximate dense E h t
  have hval := value_agrees α dense smooth h v t (smooth v).choose_spec d hd
  let s := (smooth (α d v)).choose
  obtain ⟨b,hb⟩ := approximate dense E g (s ∪ t.image h.val)
  have gval := value_agrees α dense smooth g (α d v) s (smooth _).choose_spec b
    (fun i hi => hb i (Finset.mem_union_left _ hi))
  have prod := value_agrees α dense smooth (g*h) v t (smooth v).choose_spec (b*d)
    (fun i hi => (congrArg b.val (hd i hi)).trans (hb _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i,hi,rfl⟩))))
  rw [hval,gval,prod,map_mul]; rfl

def extendedPerm (g : context ⊤ E) : Perm V where
  toFun := value α dense smooth g
  invFun := value α dense smooth g⁻¹
  left_inv v := by rw [← value_mul,inv_mul_cancel,value_one]
  right_inv v := by rw [← value_mul,mul_inv_cancel,value_one]

def completion : context ⊤ E →* Perm V where
  toFun := extendedPerm α dense smooth
  map_one' := by apply Equiv.ext; exact value_one α dense smooth
  map_mul' g h := by
    apply Equiv.ext
    intro v
    change value α dense smooth (g*h) v = value α dense smooth g (value α dense smooth h v)
    exact value_mul α dense smooth g h v

theorem agrees_dense (d : context D E) : completion α dense smooth (forget d) = α d :=
  Equiv.ext (fun v => value_agrees α dense smooth (forget d) v _ (smooth v).choose_spec d (fun _ _ => rfl))

end DenseFrucht

namespace DenseFrucht

attribute [local instance 2000] permSubmonoid

open Set Equiv

variable {A : Type u} {D : Subgroup (Perm A)} {E : Finset A} {V : Type v} (α : context D E →* Perm V)

def Preserves (G : SimpleGraph V) (f : Perm V) : Prop := ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y

/-- A permutation of the vertices has an internal graph exactly when it
commutes with the vertex action of all permutations fixing some finite support. -/
def VertexInternal (f : Perm V) : Prop := ∃ s : Finset A,
  ∀ d : context D E, Fixes s d.val → Commute (α d) f

/-- Frucht representation of the internal group of almost-constant functions
on the atoms. E is a common finite support of the graph and the isomorphism.
Only finitely supported graph automorphisms are subject to surjectivity. -/
structure GraphRealization (G : SimpleGraph V) where
  rep : codes A →* Perm V
  faithful : Function.Injective rep
  invariant : ∀ d : context D E, Preserves G (α d)
  acts : ∀ g, Preserves G (rep g)
  equivariant : ∀ (d : context D E) (c : codes A) (v : V), rep (rename d.val c) (α d v) = α d (rep c v)
  full : ∀ f : Perm V, Preserves G f → VertexInternal α f → ∃ c, rep c=f

private theorem rename_agrees {s : Finset A} {c : codes A} (fixed : ∀ g : Perm A, Fixes s g → rename g c=c)
    (d k : Perm A) (ag : ∀ i∈s,d i=k i) : rename d c=rename k c := by
  have stable := fixed (k⁻¹*d) (fun i hi => by change k.symm (d i) = i; rw [ag i hi,k.symm_apply_apply])
  have eq := congrArg (rename k) stable
  simpa only [← rename_mul,mul_inv_cancel_left] using eq

/-- Finite approximation extends graph invariance and representation
equivariance to every atom permutation fixing the finite context. -/
private theorem lift_structure (dense : Dense D) (smooth : Smooth α) (G : SimpleGraph V)
    (R : GraphRealization α G) (k : context ⊤ E) :
    Preserves G (completion α dense smooth k) ∧
    ∀ (c : codes A) (v : V), R.rep (rename k.val c) (completion α dense smooth k v) =
      completion α dense smooth k (R.rep c v) := by
  classical
  let β := completion α dense smooth
  have at_ (v : V) (s : Finset A) (hv : At α v s) (d : context D E) (agree : ∀ i∈s,d.val i=k.val i) :
      β k v=α d v := value_agrees α dense smooth k v s hv d agree
  constructor
  · intro x y
    obtain ⟨s,hs⟩ := smooth x; obtain ⟨t,ht⟩ := smooth y
    obtain ⟨d,ag⟩ := approximate dense E k (s∪t)
    change G.Adj (β k x) (β k y) ↔ _
    rw [at_ x s hs d (fun i h => ag i (Finset.mem_union_left _ h)),
        at_ y t ht d (fun i h => ag i (Finset.mem_union_right _ h))]
    exact R.invariant d x y
  · intro c v
    obtain ⟨s,hs⟩ := smooth v; obtain ⟨t,ht⟩ := smooth (R.rep c v)
    obtain ⟨u,hu⟩ := supported_code c
    obtain ⟨d,ag⟩ := approximate dense E k ((s∪t)∪u)
    have e := rename_agrees hu d.val k.val (fun i hi => ag _ (Finset.mem_union_right _ hi))
    change R.rep (rename k.val c) (β k v) = β k (R.rep c v)
    rw [← e,at_ v s hs d (fun i h => ag i (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
        at_ _ t ht d (fun i h => ag i (Finset.mem_union_left _ (Finset.mem_union_right _ h)))]
    exact R.equivariant d c v

/-- Frucht fails in every dense presentation of the basic finite-support
permutation model. The induced permutation of the graph from a transposition
of two fresh atoms is internal even if the transposition is outside D. -/
theorem frucht_obstruction [Infinite A] (dense : Dense D) (smooth : Smooth α) (G : SimpleGraph V) :
    ¬ Nonempty (GraphRealization α G) := by
  classical
  rintro ⟨R⟩
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset E
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (insert a E)
  have ba : b≠a := fun e => hb (by simp [e])
  have bE : b∉E := fun e => hb (Finset.mem_insert_of_mem e)
  let τ : context ⊤ E := ⟨Equiv.swap a b,trivial,fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun eq => ha (eq ▸ hx)) (fun eq => bE (eq ▸ hx))⟩
  let β := completion α dense smooth
  obtain ⟨graph,respects⟩ := lift_structure α dense smooth G R τ
  have inner : VertexInternal α (β τ) := by
    refine ⟨{a,b},fun d h => ?_⟩
    rw [← agrees_dense α dense smooth d]
    change β (forget d) * β τ = β τ * β (forget d)
    rw [← map_mul,← map_mul]
    apply congrArg β
    apply Subtype.ext
    change d.val * Equiv.swap a b = Equiv.swap a b * d.val
    rw [Equiv.mul_swap_eq_swap_mul,h a (by simp),h b (by simp)]
  obtain ⟨u,read⟩ := R.full (β τ) graph inner
  have comm (p : Palette) : Commute u (constant p) := by
    apply R.faithful
    rw [map_mul,map_mul,read]
    apply Equiv.ext
    intro v
    exact (respects (constant p) v).symm
  have id : β τ=1 := read.symm.trans ((congrArg R.rep (codes_centralizer u (comm left) (comm right))).trans R.rep.map_one)
  have move : R.rep (spike b) = R.rep (spike a) := by
    apply Equiv.ext
    intro v
    have e := respects (spike a) v
    rw [rename_spike,show τ.val a=b from Equiv.swap_apply_left ..] at e
    change R.rep (spike b) (β τ v) = β τ (R.rep (spike a) v) at e
    simpa only [id,Equiv.Perm.one_apply] using e
  exact ba (spike_inj (R.faithful move))

end DenseFrucht

namespace DenseFrucht

attribute [local instance 2000] permSubmonoid

open Equiv Set

/-- Internal functions from the atoms to a pure finite group are fixed under
precomposition by some finite pointwise stabilizer of the presentation. -/
def InternalFunction {A : Type u} (D : Subgroup (Perm A)) (f : A → Palette) : Prop :=
  ∃ s : Finset A, ∀ g ∈ D, Fixes s g → ∀ a, f (g a) = f a

/-- The obstruction group is exactly the model's group of all functions to
the finite pure palette, including every internally existing element. -/
theorem internal_function_iff {A : Type u} [Infinite A] {D : Subgroup (Perm A)} (dense : Dense D)
    (f : A → Palette) : InternalFunction D f ↔ f ∈ codes A := by
  classical
  constructor
  · rintro ⟨s,fix⟩
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset s
    refine ⟨s,f a,fun i hi => ?_⟩
    obtain ⟨d,hd,ag⟩ := dense (insert a s) (Equiv.swap a i)
    have ds : Fixes s d := fun j hj => (ag _ (Finset.mem_insert_of_mem hj)).trans
      (Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hj)) (fun e => hi (e ▸ hj)))
    have da : d a=i := (ag a (Finset.mem_insert_self ..)).trans (Equiv.swap_apply_left ..)
    exact da ▸ fix d hd ds a
  · intro hf
    obtain ⟨s,h⟩ := supported_code (⟨f,hf⟩ : codes A)
    refine ⟨s,fun g _ hg i => ?_⟩
    have eq := congrArg (fun c : codes A => c.val (g i)) (h g hg)
    change f (g.symm (g i)) = f (g i) at eq
    simpa only [g.symm_apply_apply] using eq.symm

/-- Pinsky's proposed converse fails: this dense free presentation has no
nonidentity internal group elements, yet a specific internal group admits
no full graph representation for any permitted finite support. -/
theorem pinsky_counterexample :
    ∃ φ : FreeGroup ℕ →* Perm Atom, Function.Injective φ ∧ Dense φ.range ∧
      (∀ f ∈ φ.range, Internal φ.range f → f=1) ∧
      ∀ (E : Finset Atom) (V : Type v) (α : context φ.range E →* Perm V), Smooth α →
        ∀ G : SimpleGraph V, ¬ Nonempty (GraphRealization α G) := by
  refine ⟨action,action_faithful,action_dense,fun _ => internal_in_range,?_⟩
  exact fun _ _ α smooth G => frucht_obstruction α action_dense smooth G

/-- This presentation also gives precisely the basic Fraenkel hereditarily
symmetric objects in every ground hierarchy carrying the recursive atom action. -/
theorem dense_basic_model {X : Type v} [MulAction (Perm Atom) X] (M : Hierarchy Atom X) (x : X) :
    Hereditary M action.range x ↔ Hereditary M ⊤ x := same_model M action_dense x

end DenseFrucht
