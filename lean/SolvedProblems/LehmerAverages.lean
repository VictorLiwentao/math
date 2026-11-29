module

public import SolvedProblems.LehmerPatterns
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Equiv.TypeTags

@[expose] public section
namespace Lehmer
open Finset

theorem range_blocks (n : ℕ) (f : ℕ→ℕ) (h : ∀ t,f (t+n)=f t) (r : ℕ) :
    (∑ t∈range (n*r),f t) = r*(∑ t∈range n,f t) := by
  have step (j t : ℕ) : f (n*j+t)=f t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,show n*j+n+t=n*j+t+n by omega,h,ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.succ_mul]
    simp only [step]

theorem rotation_period {n} (c : Code n) (t : ℕ) : rotate (t+period n) c = rotate t c := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨r,hr⟩ : n+1 ∣ period (n+1) := Nat.dvd_lcm_left _ _
    obtain ⟨j,hj⟩ : period n ∣ period (n+1) := Nat.dvd_lcm_right _ _
    have hd : tick n (t+period (n+1))=tick n t := by
      apply Fin.ext
      simp [tick,hr,Nat.add_mod]
    have rep (l : ℕ) : rotate (t+period n*l) c.2 = rotate t c.2 := by
      induction l with
      | zero => simp
      | succ l ihl => rw [Nat.mul_succ, ← Nat.add_assoc,ih,ihl]
    change (c.1+_,rotate _ _)=(c.1+_,rotate _ _)
    rw [hd,hj,rep]

theorem digit_total {n} (v : Fin (n+1)→ℕ) (a b : Fin (n+1)) :
    (∑ t∈range (period (n+1)),v (a+tick n t)) =
    ∑ t∈range (period (n+1)),v (b+tick n t) := by
  obtain ⟨r,hr⟩ : n+1 ∣ period (n+1) := Nat.dvd_lcm_left _ _
  have cyc (c : Fin (n+1)) (t : ℕ) : v (c+tick n (t+(n+1)))=v (c+tick n t) := by
    have h : tick n (t+(n+1))=tick n t := by apply Fin.ext; simp [tick]
    rw [h]
  have full (c : Fin (n+1)) : (∑ t∈range (n+1),v (c+tick n t))=∑ i,v i := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h (t : Fin (n+1)) : tick n t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    simp only [h]
    exact Equiv.sum_comp (Equiv.addLeft c) v
  rw [hr,range_blocks _ _ (cyc a),range_blocks _ _ (cyc b),full,full]

/-- A digit-local summand and a homomesic tail statistic have homomesic
sum, over the actual diagonal Lehmer rotation. -/
theorem additive_stat (F : (n : ℕ)→Code n→ℕ) (head : (n : ℕ)→Fin (n+1)→ℕ)
    (step : ∀ n (c : Code (n+1)), F (n+1) c = head n c.1 + F n c.2)
    (n : ℕ) (a b : Code n) :
    (∑ t∈range (period n), F n (rotate t a)) = ∑ t∈range (period n), F n (rotate t b) := by
  induction n with
  | zero => have : a=b := Subsingleton.elim (α := Unit) a b; rw [this]
  | succ n ih =>
    have split (c : Code (n+1)) (t : ℕ) : F (n+1) (rotate t c) =
        head n (c.1+tick n t)+F n (rotate t c.2) := step n (rotate t c)
    simp only [split,Finset.sum_add_distrib]
    rw [digit_total _ a.1 b.1]
    congr 1
    obtain ⟨r,hr⟩ : period n ∣ period (n+1) := Nat.dvd_lcm_right _ _
    rw [hr,range_blocks _ _ (fun i => congrArg (F n) (rotation_period a.2 i)),
      range_blocks _ _ (fun i => congrArg (F n) (rotation_period b.2 i)),ih]

end Lehmer
