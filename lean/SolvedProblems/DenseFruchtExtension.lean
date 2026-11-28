module

public import SolvedProblems.DenseFruchtPerm
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

noncomputable section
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
