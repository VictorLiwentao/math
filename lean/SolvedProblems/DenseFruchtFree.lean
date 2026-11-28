module

public import SolvedProblems.DenseFruchtPerm
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Equiv.List

@[expose] public section

noncomputable section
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
