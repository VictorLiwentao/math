module

public import SolvedProblems.TypeDEnumeration
public import SolvedProblems.TypeDInitial

@[expose] public section
namespace TypeDEulerian
open Polynomial
noncomputable section

/-- Brenti's type-D family, defined directly by ordinary descents, the initial
type-D descent, and the number of negative entries of a signed permutation. -/
def brenti (q : ℝ) (n : ℕ) : Poly := C (1+q)⁻¹*groupPolynomial q (n-2)

theorem brenti_row {q : ℝ} (hq : 0<q) (k : ℕ) : brenti q (k+2)=(rows q k).sum := by
  rw [brenti,Nat.add_sub_cancel,signed_identity,←mul_assoc,←map_mul,inv_mul_cancel₀ (show 1+q≠0 by linarith),map_one,one_mul]

theorem ranks_simple {q : ℝ} (hq : 0<q) (k : ℕ) :
    Nonempty (SimpleRoots (rows q (k+1)).sum (k+3)) := by
  induction k with
  | zero =>
    by_cases e : q=1
    · subst q; obtain ⟨s,_⟩ := exceptional.2; exact ⟨s⟩
    · obtain ⟨_,s,_⟩ := rank_two_three hq e; exact ⟨s⟩
  | succ k ih =>
    obtain ⟨r⟩ := ih
    obtain ⟨s,_⟩ := step hq k r
    exact ⟨s⟩

/-- Complete simple, negative real factorizations, with one rank-n root
strictly between each successive pair of rank-(n+1) roots. -/
theorem consecutive {q : ℝ} (hq : 0<q) {n : ℕ} (hn : 3≤n) :
    ∃ r : SimpleRoots (brenti q n) n, ∃ s : SimpleRoots (brenti q (n+1)) (n+1),
      strictlyAlternates r s := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at h
  subst n
  rw [brenti_row hq (k+1),brenti_row hq (k+2)]
  obtain ⟨r⟩ := ranks_simple hq k
  exact ⟨r,step hq k r⟩

theorem initial_strict {q : ℝ} (hq : 0<q) (hne : q≠1) :
    ∃ r : SimpleRoots (brenti q 2) 2, ∃ s : SimpleRoots (brenti q 3) 3, strictlyAlternates r s := by
  rw [brenti_row (k:=0) hq,brenti_row (k:=1) hq]
  exact rank_two_three hq hne

theorem initial_exception :
    brenti 1 2=(X+1)^2 ∧ ∃ s : SimpleRoots (brenti 1 3) 3, s.root 1=(-1) := by
  rw [brenti_row (k:=0) zero_lt_one,brenti_row (k:=1) zero_lt_one]
  exact exceptional

end
end TypeDEulerian
