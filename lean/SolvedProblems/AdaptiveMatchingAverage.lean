module

public import SolvedProblems.AdaptiveMatchingCount
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace ResistanceQuery
open Finset

private theorem factorial_lower (k : ℕ) : k^k≤4^k*k.factorial := by
  have a:=Nat.pow_sub_le_descFactorial (2*k) k
  have b:=Nat.choose_le_two_pow (2*k) k
  rw [show 2*k+1-k=k+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at a
  rw [pow_mul] at b
  exact (Nat.pow_le_pow_left (Nat.le_succ k) k).trans
    (a.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k.factorial b))

theorem matching_ratio_bound {m q k c : ℕ} (kp : 0<k) (km : k≤m) (cp : 0<c)
    (small : c*4*q≤k*(m+1-k)) :
    c*(q.choose k*(m-k).factorial)≤m.factorial := by
  have mass : k^k*q.choose k≤(4*q)^k := calc
    _≤(4^k*k.factorial)*q.choose k:=Nat.mul_le_mul_right _ (factorial_lower k)
    _=4^k*q.descFactorial k:=by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
    _≤_:=by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow q k)
  have cc : c≤c^k := by obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne';rw [pow_succ];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos cp)
  have scaled:=Nat.mul_le_mul cc mass
  have expb:=Nat.pow_le_pow_left small k
  rw [Nat.mul_assoc, mul_pow, mul_pow k (m+1-k)] at expb
  have final : k^k*(c*q.choose k)≤k^k*m.descFactorial k := calc
    _=c*(k^k*q.choose k):=by ring
    _≤c^k*(4*q)^k:=scaled
    _≤k^k*(m+1-k)^k:=expb
    _≤_:=Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m k)
  have simple:=Nat.le_of_mul_le_mul_left final (Nat.pow_pos kp)
  rw [←Nat.factorial_mul_descFactorial km]
  calc _=(m-k).factorial*(c*q.choose k):=by ring
       _≤_:=Nat.mul_le_mul_left _ simple

/-- Uniformly over adaptive trees with a small quadratic query budget, the
mean number of distinct positive discoveries is at most one fiftieth of m. -/
theorem discoveries_average {m q : ℕ} (hm : 100≤m) (budget : 1000000*q≤m*m)
    (A : Strategy (Request m) q) :
    50*(∑σ : Perm m,(discoveries σ A ∅).card) ≤ m*m.factorial := by
  classical
  let k:=m/100
  have kp : 0<k:=by dsimp [k];omega
  have km : k≤m:=by dsimp [k];omega
  have ratio : 100*4*q≤k*(m+1-k) := by
    have a : m≤200*k:=by dsimp [k];omega
    have b : m≤2*(m+1-k):=by dsimp [k];omega
    have h:=Nat.mul_le_mul a b
    nlinarith
  let T:=univ.filter (fun σ : Perm m=>k≤(discoveries σ A ∅).card)
  have mass : 100*T.card≤m.factorial:=(Nat.mul_le_mul_left _ (adaptive_matching_tail A km)).trans
    (matching_ratio_bound kp km (by decide) ratio)
  have bd (σ : Perm m) : (discoveries σ A ∅).card≤k+(if σ∈T then m else 0) := by
    by_cases mem:σ∈T
    · rw [if_pos mem];exact (show (discoveries σ A ∅).card≤m by simpa using (card_le_univ (discoveries σ A ∅))).trans (Nat.le_add_left ..)
    · have less : (discoveries σ A ∅).card<k:=by simpa [T,not_le] using mem
      simpa [mem] using less.le
  have sum:=sum_le_sum (s:=univ) (fun σ _=>bd σ)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at sum
  have markedSum : (∑σ : Perm m,if σ∈T then m else 0)=T.card*m := by simp [←sum_filter]
  rw [markedSum] at sum
  have kk : 100*k≤m:=by dsimp [k];omega
  nlinarith [Nat.mul_le_mul_right m.factorial kk,Nat.mul_le_mul_left m mass]

end ResistanceQuery
