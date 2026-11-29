module

public import SolvedProblems.LehmerAverages
public import Mathlib.Data.Nat.ModEq

@[expose] public section
namespace Lehmer
open Finset

def balanced {n} (f : Code n→ℕ) := ∀ a b : Code n,
  (∑ t∈range (period n),f (rotate t a)) = ∑ t∈range (period n),f (rotate t b)

theorem balanced_const {n} (k : ℕ) : balanced (n := n) (fun _ => k) := by intro a b; rfl

theorem balanced_add {n} {f g : Code n→ℕ} (hf : balanced (n := n) f) (hg : balanced (n := n) g) :
    balanced (n := n) (fun c => f c+g c) := by
  intro a b; simp only [sum_add_distrib,hf a b,hg a b]

theorem balanced_tail {n} {f : Code n→ℕ} (h : balanced (n := n) f) :
    balanced (n := n+1) (fun c => f c.2) := by
  intro a b
  change (∑ t∈range (period (n+1)),f (rotate t a.2)) = ∑ t∈range (period (n+1)),f (rotate t b.2)
  obtain ⟨r,hr⟩ : period n ∣ period (n+1) := Nat.dvd_lcm_right _ _
  rw [hr,range_blocks _ _ (fun t => congrArg f (rotation_period a.2 t)),
    range_blocks _ _ (fun t => congrArg f (rotation_period b.2 t)),h]

theorem shift_invariant (p : ℕ) (f : ℕ→ℕ) (h : ∀ t,f (t+p)=f t) (s : ℕ) :
    (∑ t∈range p,f (t+s)) = ∑ t∈range p,f t := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := Finset.sum_range_succ (fun t => f (t+s)) p
    have h2 := Finset.sum_range_succ' (fun t => f (t+s)) p
    simp only [ih,Nat.zero_add] at h1 h2
    have last : f (p+s)=f s := Nat.add_comm p s ▸ h s
    have eq (t : ℕ) : t+1+s=t+(s+1) := by omega
    simp only [eq,last] at h1 h2
    omega

theorem tick_add (n a b : ℕ) : tick n (a+b)=tick n a + tick n b := by
  apply Fin.ext
  exact Nat.add_mod _ _ _

theorem phase_pair (n : ℕ) (a b : Code (n+2)) : ∃ t : ℕ,
    a.1+tick (n+1) t=b.1 ∧ a.2.1+tick n t=b.2.1 := by
  have co : (n+2).Coprime (n+1) := by
    change (n+1+1).Coprime (n+1)
    rw [Nat.coprime_self_add_left]; simp
  let d := b.1-a.1
  let e := b.2.1-a.2.1
  let t := Nat.chineseRemainder co d.val e.val
  have h₁ : tick (n+1) t.val = d := Fin.ext (t.2.1.trans (Nat.mod_eq_of_lt d.isLt))
  have h₂ : tick n t.val = e := Fin.ext (t.2.2.trans (Nat.mod_eq_of_lt e.isLt))
  refine ⟨t,?_,?_⟩
  · rw [h₁]; simp [d]
  · rw [h₂]; simp [e]

theorem balanced_pair {n} (v : Fin (n+2)→Fin (n+1)→ℕ) :
    balanced (n := n+2) (fun c => v c.1 c.2.1) := by
  intro a b
  let f (t : ℕ) := v (rotate t a).1 (rotate t a).2.1
  obtain ⟨j,h₁,h₂⟩ := phase_pair n a b
  have cyc (t : ℕ) : f (t+period (n+2))=f t := by simp [f,rotation_period]
  have eq (t : ℕ) : v (rotate t b).1 (rotate t b).2.1 = f (t+j) := by
    change v (b.1+_) (b.2.1+_) = v (a.1+tick _ (t+j)) (a.2.1+tick _ (t+j))
    rw [Nat.add_comm t j,tick_add,tick_add,← add_assoc,← add_assoc,h₁,h₂]
  simp only [eq]
  exact (shift_invariant _ f cyc j).symm

end Lehmer
