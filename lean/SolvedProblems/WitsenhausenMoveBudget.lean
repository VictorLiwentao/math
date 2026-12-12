module
public import SolvedProblems.WitsenhausenPolyStability
public import SolvedProblems.WitsenhausenTrees

/-! Explicit perturbation budgets for the slope, jump and width margins. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {B n k : ℕ} {lam σ x y : ℝ} {a b : ℕ → ℝ}

theorem move_scale (box : ParameterBox lam σ B) (n : ℕ) :
    cap B n*xi B n ≤ tau B n^512 := by
  have h := Nat.pow_le_pow_left (rNat_lower box n) 2
  have he : 256*rNat B n^2 = 64*rNat B n^2 + 192*rNat B n^2 := by omega
  rw [xi,xiQ,he,cap,tau_eq,←pow_mul]
  push_cast
  rw [pow_add,←mul_assoc,div_pow,one_pow,mul_one_div,div_self (by positivity),one_mul]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  nlinarith

theorem width_budget (box : ParameterBox lam σ B) (n : ℕ) : 2*xi B n < mesh B n := by
  have hn := xi_pos B n
  have hx := (le_mul_of_one_le_left hn.le (cap_one B n)).trans (move_scale box n)
  have h : tau B n^256 ≤ 1/4 := (tau_pow _ _ (show 1 ≤ 256 by decide)).trans
    (by rw [pow_one]; exact tau_small B n)
  unfold mesh
  rw [show 512 = 256 + 256 by rfl,pow_add] at hx
  nlinarith [pow_pos (tau_pos B n) 256]

theorem slope_budget (B n : ℕ) : 2*tau B n^128 ≤ eta B n := by
  have h : tau B n^64 ≤ 1/4 := (tau_pow _ _ (show 1 ≤ 64 by decide)).trans
    (by rw [pow_one]; exact tau_small B n)
  unfold Grid.eta
  rw [show 128 = 64 + 64 by rfl,pow_add]
  nlinarith [pow_pos (tau_pos B n) 64]

theorem move_budget (box : ParameterBox lam σ B) (hk : k ≤ D B n+1) :
    (k:ℝ)^3*cap B n*xi B n + eta B n*xi B n ≤ tau B n^128 := by
  let t := tau B n
  have ht : 0 < t := tau_pos _ _
  have he : eta B n ≤ cap B n := (tau_pow B n (show 0 ≤ 64 by decide)).trans
    (by rw [pow_zero]; exact cap_one _ _)
  have hn := xi_pos B n
  have hk' : (k:ℝ) * t ≤ 2 := by
    have h : (k:ℝ) ≤ D B n + (1:ℝ) := by exact_mod_cast hk
    have hh : (D B n:ℝ)*t ≤ 1 := degree_scale B n
    linarith only [mul_le_mul_of_nonneg_right h ht.le,hh,show t ≤ 1/4 from tau_small B n]
  have hu : (k*t)^3*t^381+t^384 ≤ 1 := by
    apply le_trans (b := (2:ℝ)^3*(1/4)^2+(1/4)^2)
    · have hs : t ≤ 1/4 := tau_small B n
      have h₂ : t^381 ≤ t^2 := tau_pow _ _ (by decide)
      have h₃ : t^384 ≤ t^2 := tau_pow _ _ (by decide)
      exact add_le_add (mul_le_mul (by gcongr) (h₂.trans (by gcongr)) (by positivity)
        (by positivity)) (h₃.trans (by gcongr))
    norm_num
  calc
    _ ≤ (k:ℝ)^3*t^512+t^512 := by
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (move_scale box n) (by positivity))
        ((mul_le_mul_of_nonneg_right he hn.le).trans (move_scale box n))
    _ = ((k*t)^3*t^381+t^384)*t^128 := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hu

theorem tilt_move (box : ParameterBox lam σ B)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : |x-y| ≤ xi B n)
    (ha : ∀ j, |a j| ≤ cap B n) (hb : ∀ j, |a j-b j| ≤ xi B n)
    (hk : 0 < k) (hd : k ≤ D B n + 1) (i : ℕ) :
    |tilt (realPoly k a) (eta B n) i x - tilt (realPoly k b) (eta B n) i y| ≤ tau B n^128 ∧
    |deriv (realPoly k a) x-deriv (realPoly k b) y| ≤ tau B n^128 := by
  obtain ⟨hv,hd'⟩ := poly_move hx hy he (cap_one B n) ha hb hk
  have hn := xi_pos B n
  have hp : 0 ≤ eta B n := pow_nonneg (tau_pos B n).le _
  constructor
  · unfold tilt
    rw [add_sub_add_comm,←mul_sub,add_sub_add_right_eq_sub]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg hp]
    exact (add_le_add hv (mul_le_mul_of_nonneg_left he hp)).trans (move_budget box hd)
  exact hd'.trans ((le_add_of_nonneg_right (mul_nonneg hp hn.le)).trans (move_budget box hd))

end Witsenhausen.Score.Search
