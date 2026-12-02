module
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Hom.Basic
@[expose] public section
noncomputable section
namespace PowerLoci
open Finset Function
variable {B C D : Type*} [PartialOrder B] [PartialOrder C] [PartialOrder D]

/-- A mass-preserving order isomorphism of event algebras. -/
structure Iso (μ : B→ℝ) (ν : C→ℝ) where
  toOrderIso : B ≃o C
  mass : ∀ x,ν (toOrderIso x)=μ x

instance {μ : B→ℝ} {ν : C→ℝ} : CoeFun (Iso μ ν) (fun _ => B→C) := ⟨fun e => e.toOrderIso⟩
abbrev Aut (μ : B→ℝ) := Iso μ μ
def reflIso (μ : B→ℝ) : Aut μ := ⟨OrderIso.refl _,fun _ => rfl⟩
def Iso.reverse {μ : B→ℝ} {ν : C→ℝ} (e : Iso μ ν) : Iso ν μ :=
  ⟨e.toOrderIso.symm,fun y => by simpa using (e.mass (e.toOrderIso.symm y)).symm⟩
def Iso.thenIso {μ : B→ℝ} {ν : C→ℝ} {ρ : D→ℝ} (e : Iso μ ν) (f : Iso ν ρ) : Iso μ ρ :=
  ⟨e.toOrderIso.trans f.toOrderIso,fun x => (f.mass (e x)).trans (e.mass x)⟩
@[simp] theorem Iso.reverse_apply {μ : B→ℝ} {ν : C→ℝ} (e : Iso μ ν) (x : B) :
    e.reverse (e x)=x := e.toOrderIso.symm_apply_apply x
@[simp] theorem Iso.apply_reverse {μ : B→ℝ} {ν : C→ℝ} (e : Iso μ ν) (y : C) :
    e (e.reverse y)=y := e.toOrderIso.apply_symm_apply y

def Intertwines {μ : B→ℝ} {ν : C→ℝ} (f : B→C) (T : Aut μ) (U : Aut ν) := ∀ x,f (T x)=U (f x)
def Conjugate {μ : B→ℝ} {ν : C→ℝ} (T : Aut μ) (U : Aut ν) := ∃ e : Iso μ ν,Intertwines e T U
def HasRoot {μ : B→ℝ} (n : ℕ) (T : Aut μ) := ∃ r : Aut μ,∀ x,(r : B→B)^[n] x=T x
def Ergodic {μ : B→ℝ} [BoundedOrder B] (T : Aut μ) := ∀ x,T x=x → x=⊥ ∨ x=⊤

theorem inter_reverse {μ : B→ℝ} {ν : C→ℝ} {T : Aut μ} {U : Aut ν} {e : Iso μ ν}
    (h : Intertwines e T U) : Intertwines e.reverse U T := by
  intro y; apply e.toOrderIso.injective
  change e (e.reverse (U y))=e (T (e.reverse y)); rw [h,e.apply_reverse,e.apply_reverse]

theorem inter_iter {α β : Type*} {f : α→β} {s : α→α} {t : β→β} (h : ∀ x,f (s x)=t (f x)) (n : ℕ) (x : α) :
    f (s^[n] x)=t^[n] (f x) := (show Semiconj f s t from h).iterate_right n x

theorem root_commute {α : Type*} {f t : α→α} {n : ℕ} (h : ∀ x,f^[n] x=t x) (x : α) :
    f (t x)=t (f x) := by
  rw [←h,←h]
  exact (Function.Commute.self_iterate f n) x

def meanMass {ι : Type*} [Fintype ι] (μ : B→ℝ) (f : ι→B) := (Fintype.card ι:ℝ)⁻¹ * ∑ i,μ (f i)

def remap {ι : Type*} [Fintype ι] {μ : B→ℝ} {ν : C→ℝ} (π : Equiv.Perm ι) (e : ι→Iso μ ν) :
    Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν) where
  toOrderIso := {
    toFun f i := e i (f (π i))
    invFun g i := (e (π.symm i)).reverse (g (π.symm i))
    left_inv f := by funext i; simp
    right_inv g := by funext i; simp
    map_rel_iff' := by
      intro f g
      constructor
      · intro h i
        have eq := (e (π.symm i)).toOrderIso.le_iff_le.mp (h (π.symm i))
        simpa using eq
      · intro h i; exact (e i).toOrderIso.monotone (h (π i)) }
  mass := by
    intro f
    change (Fintype.card ι:ℝ)⁻¹ * (∑ i,ν (e i (f (π i))))=_
    simp only [Iso.mass]
    exact congrArg (fun t : ℝ => (Fintype.card ι:ℝ)⁻¹ * t) (Equiv.sum_comp π (fun i => μ (f i)))

def diagonal {ι : Type*} [Fintype ι] {μ : B→ℝ} (T : ι→Aut μ) : Aut (meanMass (ι:=ι) μ) :=
  remap (Equiv.refl _) T

theorem remap_apply {ι : Type*} [Fintype ι] {μ : B→ℝ} {ν : C→ℝ} (π : Equiv.Perm ι)
    (e : ι→Iso μ ν) (f : ι→B) (i : ι) : remap π e f i=e i (f (π i)) := rfl
theorem diag_apply {ι : Type*} [Fintype ι] {μ : B→ℝ} (T : ι→Aut μ) (f : ι→B) (i : ι) :
    diagonal T f i=T i (f i) := rfl

end PowerLoci
