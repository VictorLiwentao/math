module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Basic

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
