module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace Parking
open Finset
noncomputable section
variable {I X : Type*} [Fintype I]

theorem supp_ext {p q : Σ S : Finset I, S→X} (h : p.1=q.1)
    (e : ∀ i hi hj, p.2 ⟨i,hi⟩ = q.2 ⟨i,hj⟩) : p=q := by
  rcases p with ⟨s,f⟩
  rcases q with ⟨t,g⟩
  dsimp at h
  subst t
  congr 1
  funext i
  exact e i i.2 i.2

/-- Choose the places at which a function takes a value, then fill them. -/
def optional (I X : Type*) [Fintype I] : (I→Option X) ≃ (Σ S : Finset I, S→X) := by
  classical
  let supp (f : I→Option X) := univ.filter (fun i => (f i).isSome)
  let enc (f : I→Option X) : (Σ S : Finset I, S→X) :=
    ⟨supp f, fun i => (f i).get ((mem_filter.mp i.2).2)⟩
  let dec (p : Σ S : Finset I, S→X) (i : I) := if h : i∈p.1 then some (p.2 ⟨i,h⟩) else none
  refine ⟨enc, dec,?_,?_⟩
  · intro f; funext i
    cases h : f i <;> simp [enc,dec,supp,h]
  · rintro ⟨s,f⟩
    have hs : supp (dec ⟨s,f⟩) = s := by ext i; by_cases h : i∈s <;> simp [supp,dec,h]
    apply supp_ext hs
    intro i hi hj
    simp [enc,dec,hj]

def marks {s : ℕ} (f : Fin s→Option (Fin s)) := univ.filter (fun i => f i=none)

theorem marks_ext {s} {p q : Σ f : Fin s→Option (Fin s), Finset (marks f)} (e : p.1=q.1)
    (h : ∀ i hi hj, (⟨i,hi⟩ : marks p.1)∈p.2 ↔ (⟨i,hj⟩ : marks q.1)∈q.2) : p=q := by
  rcases p with ⟨f,t⟩
  rcases q with ⟨g,v⟩
  dsimp at e
  subst g
  congr 1
  ext i
  exact h i i.2 i.2

def shrink {s} (f : Fin s→Option (Fin (s+1))) (i : Fin s) := (f i).bind (finSuccEquiv s)

def restore {s} (g : Fin s→Option (Fin s)) (t : Finset (marks g)) (i : Fin s) : Option (Fin (s+1)) :=
  if h : i∈marks g then if (⟨i,h⟩ : marks g)∈t then none else some 0 else (g i).map Fin.succ

def oldMarks {s} (f : Fin s→Option (Fin (s+1))) : Finset (marks (shrink f)) :=
  univ.filter (fun i => f i.val=none)

theorem shrink_restore {s} (g : Fin s→Option (Fin s)) (t : Finset (marks g)) :
    shrink (restore g t)=g := by
  funext i
  cases h : g i with
  | none =>
    have hm : i∈marks g := by simp [marks,h]
    by_cases ht : (⟨i,hm⟩ : marks g)∈t <;> simp [shrink,restore,hm,ht]
  | some v =>
    have hm : i∉marks g := by simp [marks,h]
    simp [shrink,restore,hm,h]

theorem restore_shrink {s} (f : Fin s→Option (Fin (s+1))) :
    restore (shrink f) (oldMarks f)=f := by
  funext i
  cases h : f i with
  | none =>
    have hm : i∈marks (shrink f) := by simp [marks,shrink,h]
    have ht : (⟨i,hm⟩ : marks (shrink f))∈oldMarks f := mem_filter.mpr ⟨mem_univ _,h⟩
    simp [restore,hm,ht]
  | some x =>
    cases x using Fin.cases with
    | zero =>
      have hm : i∈marks (shrink f) := by simp [marks,shrink,h]
      have ht : (⟨i,hm⟩ : marks (shrink f))∉oldMarks f := fun e => by
        have he : f i=none := (mem_filter.mp e).2
        simp [h] at he
      simp [restore,hm,ht]
    | succ v =>
      have hm : i∉marks (shrink f) := by simp [marks,shrink,h]
      simp [restore,hm,shrink,h]

/-- When the least preference is removed, distinguish old reservations
from freshly zero preferences among the new reservations. -/
def tailEquiv (s : ℕ) :
    (Fin s → Option (Fin (s+1))) ≃ (Σ f : Fin s→Option (Fin s), Finset (marks f)) where
  toFun f := ⟨shrink f,oldMarks f⟩
  invFun p := restore p.1 p.2
  left_inv := restore_shrink
  right_inv := by
    rintro ⟨g,t⟩
    apply marks_ext (shrink_restore g t)
    intro i hi hj
    change (⟨i,hi⟩ : marks (shrink (restore g t)))∈oldMarks (restore g t) ↔ _
    simp only [oldMarks,mem_filter,mem_univ,true_and]
    simp [restore,hj]

end
end Parking
