module

public import SolvedProblems.ParkingSweep
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Parking
open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}

def droppedHead (y : Option (Fin (s+1))) := y.bind (finSuccEquiv s)

theorem tally_step (S : Finset I) (e : S→Fin s) (y : Option (Fin (s+1)))
    (f : Fin s→Option (Fin s)) (t : Finset (marks f)) (j : ℕ) :
    tally (j+1) (filled S e) (Fin.cons y (restore f t)) =
    (if ∃ v, droppedHead y=some v ∧ j≤v.val then 1 else 0) + tally j e f := by
  unfold tally
  rw [early_sum,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,restore_tally]
  have p : (∃ v, y=some v ∧ j+1≤v.val) ↔ ∃ v, droppedHead y=some v ∧ j≤v.val := by
    rcases y with _ | x
    · simp [droppedHead]
    · cases x using Fin.cases <;> simp [droppedHead]
  simp only [p]; omega

theorem ex_step (y : Option (Fin (s+1))) (f : Fin s→Option (Fin s)) (t : Finset (marks f)) :
    ex (Fin.cons y (restore f t)) = (if (droppedHead y).isSome then 1 else 0) + ex f := by
  unfold ex
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,restore_ex]
  rcases y with _ | x
  · simp [droppedHead]
  · cases x using Fin.cases <;> simp [droppedHead]

theorem tally_attach (v : Fin s) (e : I→Fin s) (f : Fin s→Option (Fin s)) (j : ℕ) :
    tally j (attach v e) f = (if j≤v.val then 1 else 0) + tally j e f := by
  simp only [tally,Fintype.sum_option,attach,Option.elim,add_assoc]
  congr 2

theorem legal_step (S : Finset I) (e : S→Fin s) (y : Option (Fin (s+1)))
    (f : Fin s→Option (Fin s)) (t : Finset (marks f)) :
    legal (filled S e) (Fin.cons y (restore f t)) ↔
    Fintype.card I ≤ (if y=none then 1 else 0) + t.card ∧
    match droppedHead y with
    | none => legal e f
    | some v => legal (attach v e) f := by
  have zero := tally_zero (filled S e) (Fin.cons y (restore f t))
  rw [mark_count] at zero
  constructor
  · intro h
    refine ⟨zero.mp (by simpa using h 0),?_⟩
    cases eq : droppedHead y with
    | none =>
      intro j; have v := h (j+1)
      simpa [tally_step,eq] using v
    | some v =>
      intro j; have w := h (j+1)
      simpa [tally_step,eq,tally_attach] using w
  · rintro ⟨z,h⟩ (_|j)
    · simpa using zero.mpr z
    · rw [tally_step]
      cases eq : droppedHead y with
      | none =>
        simp [eq] at h ⊢
        exact h j
      | some v =>
        simp [eq] at h ⊢
        simpa [tally_attach] using h j

variable {R : Type*} [CommSemiring R]
def reward (x : R) (u : I→Fin s) (f : Fin s→Option (Fin s)) : R := by
  classical exact if legal u f then x^(ex f) else 0

def weight (x : R) (b : ℕ) (u : I→Fin s) (f : Fin s→Option (Fin s)) : R :=
  if (marks f).card=b then reward x u f else 0

def total (x : R) (I : Type*) [Fintype I] [DecidableEq I] (s b : ℕ) : R :=
  ∑ f : Fin s→Option (Fin s), ∑ u : I→Fin s, weight x b u f

theorem weight_step (x : R) (b : ℕ) (S : Finset I) (e : S→Fin s) (y : Option (Fin (s+1)))
    (f : Fin s→Option (Fin s)) (t : Finset (marks f)) :
    weight x b (filled S e) (Fin.cons y (restore f t)) =
    if Fintype.card I≤b ∧ (if y=none then 1 else 0)+t.card=b then
      match droppedHead y with
      | none => reward x e f
      | some v => x * reward x (attach v e) f
    else 0 := by
  classical
  unfold weight
  rw [mark_count]
  by_cases c : (if y=none then 1 else 0)+t.card=b
  · simp only [c,ite_true,and_true]
    by_cases h : Fintype.card I≤b
    · simp only [h,ite_true]
      unfold reward
      rw [legal_step,ex_step,c]
      simp only [h,true_and]
      cases d : droppedHead y with
      | none => simp
      | some v => by_cases hv : legal (attach v e) f <;> simp [hv,pow_add]
    · simp [reward,legal_step,c,h]
  · simp [c]

end
end Parking
