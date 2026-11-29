module

public import SolvedProblems.LehmerPhases
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Lehmer
open Finset
def filler : (n : ℕ)→Code n
  | 0 => ()
  | n+1 => (0,filler n)

def tripSum {n} (f : Trip n→ℕ) (a : Trip n) := ∑ t∈range (period (n+3)), f (shift t a)

theorem shift_cyclic {n} (a : Trip n) (t : ℕ) : shift (t+period (n+3)) a=shift t a := by
  let c : Code (n+3) := (a.1,a.2.1,a.2.2,filler n)
  exact congrArg (getTrip (n := n)) (rotation_period c t)

theorem score_on_class {n} (f : Trip n→ℕ) (a b : Trip n)
    (same : 2∣n+1 → parity a=parity b) : tripSum f a=tripSum f b := by
  obtain ⟨j,h⟩ := phase_trip a b same
  subst b
  unfold tripSum
  simp only [← shift_comp]
  simp_rw [Nat.add_comm j]
  exact (shift_invariant _ (fun t => f (shift t a)) (fun t => congrArg f (shift_cyclic a t)) j).symm

def slide {n} (t : ℕ) : Trip n ≃ Trip n :=
  (Equiv.addRight (tick (n+2) t)).prodCongr
    ((Equiv.addRight (tick (n+1) t)).prodCongr (Equiv.addRight (tick n t)))

abbrev Fiber {n} (a : Trip n) := {u : Trip n // parity u=parity a}

theorem fiber_total {n} (f : Trip n→ℕ) (a : Trip n) (even : 2∣n+1) :
    Fintype.card (Fiber a)*tripSum f a = period (n+3)*(∑ v : Fiber a, f v.val) := by
  have stable (t : ℕ) : (∑ u : Fiber a, f (shift t u.val))=∑ u : Fiber a, f u.val := by
    let E : Fiber a ≃ Fiber a := Equiv.subtypeEquiv (slide t) (fun u => by
      change parity u=parity a ↔ parity (shift t u)=parity a
      rw [same_parity_shift _ _ even])
    exact Equiv.sum_comp E (fun u => f u.val)
  calc
    _ = ∑ u : Fiber a, tripSum f u.val := by
      have same (u : Fiber a) := score_on_class f u.val a (fun _ => u.2)
      simp [same]
    _ = ∑ t∈range (period (n+3)), ∑ u : Fiber a, f (shift t u.val) := by unfold tripSum; rw [Finset.sum_comm]
    _ = _ := by simp [stable]

/-- A parity-switching bijection preserving the event equates the two
possible orbital averages; this also handles the coprime case. -/
theorem balanced_trip {n} (f : Trip n→ℕ)
    (switch : 2∣n+1 → ∃ T : Trip n ≃ Trip n,
        (∀ u, parity (T u)≠parity u) ∧ (∀ u, f (T u)=f u)) :
    balanced (n := n+3) (fun c => f (getTrip c)) := by
  intro c d
  let a := getTrip c
  let b := getTrip d
  change tripSum f a=tripSum f b
  by_cases e : 2∣n+1
  · by_cases eq : parity a=parity b
    · exact score_on_class f a b (fun _ => eq)
    obtain ⟨T,flip,pres⟩ := switch e
    let E : Fiber a≃Fiber b := Equiv.subtypeEquiv T (fun u => by
      have h := flip u
      unfold parity at eq h ⊢
      omega)
    have card := Fintype.card_congr E
    have event : (∑ u : Fiber a, f u.val)=∑ u : Fiber b, f u.val := by
      rw [← Equiv.sum_comp E (fun u => f u.val)]
      exact sum_congr rfl (fun i _ => (pres i.val).symm)
    have h := fiber_total f a e
    rw [event,← fiber_total f b e,← card] at h
    letI : Nonempty (Fiber a) := ⟨a,rfl⟩
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h
  · exact score_on_class f a b (fun eq => False.elim (e eq))

end Lehmer
