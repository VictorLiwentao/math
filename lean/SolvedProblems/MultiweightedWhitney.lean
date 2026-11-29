module

public import SolvedProblems.MultiweightedBell
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace Multiweighted
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

theorem h_is_unit (r) : IsUnit (hseries r) := isUnit_iff_constantCoeff.mpr (by rw [h_constant]; exact isUnit_one)
def hUnit (r : ℕ) : Seriesˣ := (h_is_unit r).unit
@[simp] theorem hUnit_coe (r) : (hUnit r : Series)=hseries r := (h_is_unit r).unit_spec

def candidate (r N j : ℕ) : ℚ := fac N /fac j * coeff (N-j) ((↑(hUnit r)⁻¹:Series)^(N+1))

theorem no_parts {n k r} (lt : n<k) : Fintype.card (Part n k r)=0 := by
  haveI : IsEmpty (Part n k r) := ⟨fun p => (not_lt_of_ge p.blocks_le) lt⟩
  simp

theorem candidate_inverse {N K : ℕ} (r : ℕ) (hk : K≤N) :
    (∑ j∈range (N+1),candidate r N j * Fintype.card (Part (j+1) (K+1) r)) = if N=K then 1 else 0 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  subst N
  have smaller : (∑ j∈range K,candidate r (K+m) j * Fintype.card (Part (j+1) (K+1) r))=0 := by
    apply sum_eq_zero; intro j hj
    simp [no_parts (r:=r) (Nat.succ_lt_succ (mem_range.mp hj))]
  rw [show K+m+1=K+(m+1) by omega,sum_range_add,smaller,zero_add]
  have inv := inverse_coefficient (hUnit r) m K
  rw [← Nat.sum_antidiagonal_swap,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at inv
  simp only [Prod.swap,Prod.fst,Prod.snd,hUnit_coe] at inv
  calc
    _ = fac (K+m)/fac (K+1) *
          ∑ j∈range (m+1),coeff (m-j) ((↑(hUnit r)⁻¹:Series)^(K+1+m))*
            (((K+1+j:ℕ):ℚ)*coeff j ((hseries r)^(K+1))) := by
      rw [mul_sum]
      apply sum_congr rfl; intro j hj
      rw [card_power (by omega : K+1≤K+j+1),candidate]
      rw [show K+m-(K+j)=m-j by omega,show K+j+1-(K+1)=j by omega,
        show K+m+1=K+1+m by omega,fac_succ (K+j)]
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [inv]
      by_cases h : m=0
      · subst m; simp [fac_succ]; field_simp
      · simp [h,show K+m≠K by omega]

theorem whitney_pos_inverse (N K r : ℕ) :
    (∑ j∈range (N+1),whitney (N+1) (j+1) r * Fintype.card (Part (j+1) (K+1) r)) =
      if N=K then 1 else 0 := by
  have e := whitney_inverse (N+1) (K+1) r
  rw [Fin.sum_univ_succ] at e
  change whitney (N+1) 0 r * Fintype.card (Part 0 (K+1) r) +
    (∑ i : Fin (N+1),whitney (N+1) (i.val+1) r*Fintype.card (Part (i.val+1) (K+1) r)) = _ at e
  rw [no_parts (r:=r) (Nat.zero_lt_succ K),Nat.cast_zero,mul_zero,zero_add] at e
  rw [← Fin.sum_univ_eq_sum_range (fun j => whitney (N+1) (j+1) r * Fintype.card (Part (j+1) (K+1) r))]
  simpa only [Nat.add_left_inj] using e

/-- Explicit inverse of the weighted block-count incidence matrix. -/
theorem whitney_formula (r N j : ℕ) (hj : j≤N) : whitney (N+1) (j+1) r=candidate r N j := by
  suffices ∀ d j, j≤N → N-j=d → whitney (N+1) (j+1) r=candidate r N j by exact this _ _ hj rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hj hd
    have a := whitney_pos_inverse N j r
    have b := candidate_inverse r hj
    have sub : (∑ i∈range (N+1),(whitney (N+1) (i+1) r-candidate r N i)*
        Fintype.card (Part (i+1) (j+1) r))=0 := by
      simp_rw [sub_mul,sum_sub_distrib,a,b,sub_self]
    rw [sum_eq_single j] at sub
    · simpa [Fintype.card_unique,sub_eq_zero] using sub
    · intro i hi ne
      by_cases e : i<j
      · simp [no_parts (r:=r) (Nat.succ_lt_succ e)]
      · rw [ih (N-i) (by have := mem_range.mp hi; omega) i (by simpa using mem_range.mp hi) rfl]; simp
    · simp [hj]

end
end Multiweighted
