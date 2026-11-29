module

public import SolvedProblems.ParkingChoices
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace Parking
open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}

def filled (S : Finset I) (e : S→Fin s) (i : I) : Fin (s+1) :=
  if h : i∈S then (e ⟨i,h⟩).succ else 0

def earlyEquiv (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    (I→Fin (s+1)) ≃ (Σ S : Finset I, S→Fin s) :=
  (Equiv.arrowCongr (Equiv.refl I) (finSuccEquiv s)).trans (optional I (Fin s))

theorem early_inverse (S : Finset I) (e : S→Fin s) :
    (earlyEquiv I s).symm ⟨S,e⟩ = filled S e := by
  classical
  funext i
  by_cases h : i∈S <;> simp [earlyEquiv,optional,filled,Equiv.arrowCongr,h]

/-- Number of pending preferences at least j. An absent value in a late
car is a reservation from a previous step, hence contributes nothing. -/
def tally (j : ℕ) (u : I→Fin s) (f : Fin s→Option (Fin s)) : ℕ :=
  (∑ i, if j≤(u i).val then 1 else 0) +
   ∑ i, if ∃ v, f i=some v ∧ j≤v.val then 1 else 0

def legal (u : I→Fin s) (f : Fin s→Option (Fin s)) :=
  ∀ j : ℕ, tally j u f ≤ s-j

def ex (f : Fin s→Option (Fin s)) : ℕ :=
  ∑ i, if ∃ v, f i=some v ∧ i<v then 1 else 0

def attach (v : Fin s) (e : I→Fin s) : Option I→Fin s := fun i => i.elim v e

theorem tally_zero (u : I→Fin s) (f : Fin s→Option (Fin s)) :
    tally 0 u f ≤ s ↔ Fintype.card I ≤ (marks f).card := by
  have point (i : Fin s) :
      (if ∃ v, f i=some v ∧ 0≤v.val then 1 else 0) + (if f i=none then 1 else 0) = 1 := by
    cases h : f i <;> simp [h]
  have h : (∑ i,if ∃ v, f i=some v ∧ 0≤v.val then 1 else 0) +
      (∑ i,if f i=none then 1 else 0) = s := by
    rw [← Finset.sum_add_distrib]
    simp only [point,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  unfold tally marks
  rw [Finset.card_filter]
  simp only [Nat.zero_le,ite_true,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h ⊢
  omega

theorem early_sum (S : Finset I) (e : S→Fin s) (j : ℕ) :
    (∑ i, if j+1≤(filled S e i).val then 1 else 0) = ∑ i : S, if j≤(e i).val then 1 else 0 := by
  classical
  let w (i : I) := if j+1≤(filled S e i).val then 1 else 0
  change ∑ i,w i = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => show w x=0 by simp [w,filled,hx]), Finset.sum_subtype S (fun _ => Iff.rfl) w]
  apply Finset.sum_congr rfl
  intro i _; simp [w,filled]

theorem restore_tally (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (i : Fin s) (j : ℕ) :
    (∃ v, restore f t i=some v ∧ j+1≤v.val) ↔ ∃ v, f i=some v ∧ j≤v.val := by
  by_cases h : i∈marks f
  · have eq : f i=none := (mem_filter.mp h).2
    by_cases ht : (⟨i,h⟩ : marks f)∈t <;> simp [restore,h,ht,eq]
  · cases eq : f i with
    | none => exact False.elim (h (by simp [marks,eq]))
    | some x => simp [restore,h,eq]

theorem restore_ex (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (i : Fin s) :
    (∃ v, restore f t i=some v ∧ i.succ<v) ↔ ∃ v, f i=some v ∧ i<v := by
  by_cases h : i∈marks f
  · have eq : f i=none := (mem_filter.mp h).2
    by_cases ht : (⟨i,h⟩ : marks f)∈t <;> simp [restore,h,ht,eq]
  · cases eq : f i with
    | none => exact False.elim (h (by simp [marks,eq]))
    | some x => simp [restore,h,eq]

theorem mark_count (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (y : Option (Fin (s+1))) :
    (marks (Fin.cons y (restore f t))).card = (if y=none then 1 else 0) + t.card := by
  classical
  have rest : ∑ i : Fin s, (if restore f t i=none then 1 else 0) = t.card := by
    let w (i : Fin s) := if restore f t i=none then 1 else 0
    change ∑ i,w i = _
    have vanish (i : Fin s) (_ : i∈univ) (hi : i∉marks f) : w i=0 := by
      have ne : f i≠none := fun eq => hi (by simp [marks,eq])
      simp [w,restore,hi,ne]
    rw [← Finset.sum_subset (Finset.subset_univ (marks f)) vanish,
      Finset.sum_subtype (F := (marks f).fintypeCoeSort) (marks f) (fun i => Iff.rfl) w]
    have point (i : marks f) : w i = if i∈t then 1 else 0 := by
      by_cases ht : i∈t <;> simp [w,restore,i.2,ht]
    simp only [point]
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
  unfold marks
  rw [Finset.card_filter,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,rest]
  congr 1

end
end Parking
