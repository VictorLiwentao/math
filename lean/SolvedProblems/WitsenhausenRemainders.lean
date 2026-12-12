module
public import SolvedProblems.WitsenhausenPolyBridge

/-! Long division on coefficient lists. The degree decreases at each
cancellation of a leading term, including division by a constant. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial

def multiple (p q : Uni) : Uni :=
  times q (times (lit ((headInfo p).2 / (headInfo q).2))
    (power variableX ((headInfo p).1 - (headInfo q).1)))

def cancel (p q : Uni) := minus p (multiple p q)

theorem cancel_mod (p q : Uni) : poly (cancel p q) % poly q = poly p % poly q := by
  apply mod_eq_of_dvd_sub
  rw [cancel,poly_minus,sub_right_comm,sub_self,zero_sub]
  simp only [multiple,poly_times]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem cancel_degree {p q : Uni} (hp : poly p ≠ 0) (hq : poly q ≠ 0)
    (h : (poly q).natDegree ≤ (poly p).natDegree) :
    (poly (cancel p q)).degree < (poly p).degree := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have hr := leadingCoeff_ne_zero.mpr hq
  have hn := div_ne_zero hl hr
  rw [cancel,multiple,poly_minus,poly_times,poly_times,poly_lit,poly_pow,poly_var,
      Rat.cast_div,(info p).1,(info q).1,(info p).2,(info q).2]
  apply degree_sub_lt_left _ hp
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one,
        mul_div_cancel₀ _ hr]
  · rw [degree_eq_natDegree hp,degree_eq_natDegree (mul_ne_zero hq
        (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ X_ne_zero))),
        natDegree_mul hq (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ X_ne_zero)),
        natDegree_C_mul hn,natDegree_X_pow,Nat.add_sub_of_le h]

def divideSteps (q : Uni) : ℕ → Uni → Uni
  | 0, p => p
  | k+1, p =>
    if (headInfo p).2 = 0 ∨ (headInfo p).1 < (headInfo q).1 then p
    else divideSteps q k (cancel p q)

theorem steps_mod {p q : Uni} {k : ℕ} (hq : poly q ≠ 0) (hk : (poly p).degree < k) :
    poly (divideSteps q k p) = poly p % poly q := by
  induction k generalizing p with
  | zero =>
    have hz : poly p = 0 := by
      by_contra h
      rw [degree_eq_natDegree h] at hk
      exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hk)
    simp [divideSteps,hz]
  | succ k ih =>
    rw [divideSteps]
    split
    next h =>
      rcases h with h|h
      · simp [(head_zero _).mp h]
      rw [(info p).1,(info q).1] at h
      exact ((mod_eq_self_iff hq).mpr (degree_lt_degree h)).symm
    next h =>
      rw [not_or,head_zero,(info p).1,(info q).1,not_lt] at h
      rw [←cancel_mod p q]
      apply ih
      have he := cancel_degree h.1 hq h.2
      rw [degree_eq_natDegree h.1] at he hk
      exact he.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hk)))

def remainderQ (p q : Uni) := divideSteps q ((headInfo p).1+1) p

theorem remainderQ_eq (p q : Uni) (hq : poly q ≠ 0) :
    poly (remainderQ p q) = poly p % poly q := by
  apply steps_mod hq
  rw [(info p).1]
  exact (degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))

end Witsenhausen.Score.Exact
