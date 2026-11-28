module

public import SolvedProblems.DenseFruchtPerm
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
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
