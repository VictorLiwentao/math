module

public import SolvedProblems.AtomicGrowthCounting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

open AtomicGrowth Finset

namespace PermutationLimit

noncomputable def weight (L : ℝ) (n : ℕ) : ℝ := L^n/(n:ℝ)^2

theorem weight_pos {L : ℝ} (hL : 0<L) {n : ℕ} (hn : 0<n) : 0<weight L n := by
  unfold weight; positivity

theorem reciprocal_sum (n : ℕ) : (∑ i : Fin (n+1), 1/((i.val:ℝ)+1)^2) ≤ 2-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [Fin.sum_univ_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    have ha : 0<(k:ℝ)+1 := by positivity
    have hb : 0<(k:ℝ)+1+1 := by positivity
    have adv : 1/((k:ℝ)+1+1)^2 ≤ 1/((k:ℝ)+1)-1/((k:ℝ)+1+1) := by
      field_simp
      nlinarith
    linarith

theorem sum_square (n : ℕ) : (∑ i : Fin n, 1/((i.val:ℝ)+1)^2) ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ k => exact (reciprocal_sum k).trans (sub_le_self _ (by positivity))

theorem weight_convolution {L : ℝ} (hL : 0<L) (n : ℕ) :
    (∑ i : Fin n, weight L (i.val+1)*weight L (n-i.val)) ≤ 16*weight L (n+1) := by
  let u (i : Fin n) := 1/((i.val:ℝ)+1)^2
  have wt := (weight_pos hL (Nat.zero_lt_succ n)).le
  have single (i : Fin n) : weight L (i.val+1)*weight L (n-i.val) ≤
      (2*weight L (n+1))*(u i + u (Fin.rev i)) := by
    let a := i.val+1
    let b := n-i.val
    have ha : 0<(a:ℝ) := by dsimp [a]; positivity
    have bpos : 0<b := Nat.sub_pos_of_lt i.isLt
    have hb : 0<(b:ℝ) := by exact_mod_cast bpos
    have ab : a+b=n+1 := by dsimp [a,b]; have := i.isLt; omega
    have rev : (Fin.rev i).val+1 = b := by
      simp only [Fin.val_rev]; dsimp [b]; have := i.isLt; omega
    have ur : u (Fin.rev i) = 1/(b:ℝ)^2 := by change 1/(((Fin.rev i).val:ℝ)+1)^2 = _; rw [←Nat.cast_succ]; exact congrArg (fun z : ℕ => 1/(z:ℝ)^2) rev
    have ui : u i = 1/(a:ℝ)^2 := by simp [u,a]
    rw [ur,ui,←ab]
    change (L^a/(a:ℝ)^2)*(L^b/(b:ℝ)^2) ≤
      (2*(L^(a+b)/((a+b:ℕ):ℝ)^2))*(1/(a:ℝ)^2+1/(b:ℝ)^2)
    rw [pow_add L a b,Nat.cast_add a b]
    have hab : 0<(a:ℝ)+b := by positivity
    have e1 : 1/(a:ℝ)^2*(1/(b:ℝ)^2) ≤ (2/((a:ℝ)+b)^2)*(1/(a:ℝ)^2+1/(b:ℝ)^2) := by
      field_simp
      nlinarith [sq_nonneg ((a:ℝ)-b)]
    have := mul_le_mul_of_nonneg_left e1 (pow_nonneg hL.le a)
    exact (show (L^a/(a:ℝ)^2)*(L^b/(b:ℝ)^2) = L^b*(L^a*(1/(a:ℝ)^2*(1/(b:ℝ)^2))) by ring).trans_le
      ((mul_le_mul_of_nonneg_left this (pow_nonneg hL.le b)).trans_eq (by ring))
  calc _ ≤ ∑ i : Fin n, (2*weight L (n+1))*(u i+u (Fin.rev i)) := sum_le_sum fun i _ => single i
       _ = (2*weight L (n+1))*((∑ i : Fin n,u i)+(∑ i : Fin n,u i)) := by
          rw [←mul_sum,Finset.sum_add_distrib]
          have he : (∑ i : Fin n, u i.rev) = ∑ i : Fin n, u i := Equiv.sum_comp Fin.revPerm u
          rw [he]
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (sum_square n) wt,wt]

end PermutationLimit
