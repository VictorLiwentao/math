module
public import SolvedProblems.WitsenhausenBoxes

/-! Stability under simultaneous coefficient and argument perturbations. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

open Finset
noncomputable section

variable {x y e C : ℝ} {k : ℕ} {a b : ℕ → ℝ}

theorem power_move (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : |x-y| ≤ e) (j : ℕ) :
    |x^j-y^j| ≤ j*e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    apply le_trans (abs_sub_le _ (x^j*y) _)
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_pow]
    push_cast
    have h₁ := (mul_le_of_le_one_left (abs_nonneg (x-y))
      (pow_le_one₀ (abs_nonneg _) hx (n := j))).trans he
    have h₂ := (mul_le_of_le_one_right (abs_nonneg (x^j-y^j)) hy).trans ih
    linarith only [h₁,h₂]

theorem term_move (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : |x-y| ≤ e) (hc : 1 ≤ C)
    {u v : ℝ} (hu : |u| ≤ C) (hv : |u-v| ≤ e) {j : ℕ} (hj : j < k) :
    |u*x^j-v*y^j| ≤ k*C*e := by
  have hn := (abs_nonneg _).trans he
  have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
  apply le_trans (abs_sub_le _ (u*y^j) _)
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_pow]
  calc
    _ ≤ C*(j*e) + C*e := add_le_add
      (mul_le_mul hu (power_move hx hy he j) (abs_nonneg _) (by linarith))
      (((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans hv).trans
        (le_mul_of_one_le_left hn hc))
    _ = ((j:ℝ)+1)*C*e := by ring
    _ ≤ _ := by gcongr

theorem poly_deriv (k : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv (realPoly k a) x = ∑ j ∈ range k, (j:ℝ)*(a j*x^(j-1)) := by
  apply HasDerivAt.deriv
  unfold realPoly
  apply HasDerivAt.fun_sum
  intro j _
  rw [mul_left_comm]
  exact (hasDerivAt_pow j x).const_mul _

theorem poly_move (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : |x-y| ≤ e) (hc : 1 ≤ C)
    (ha : ∀ i, |a i| ≤ C) (hb : ∀ i, |a i-b i| ≤ e) (hk : 0 < k) :
    |realPoly k a x-realPoly k b y| ≤ (k:ℝ)^3*C*e ∧
    |deriv (realPoly k a) x-deriv (realPoly k b) y| ≤ (k:ℝ)^3*C*e := by
  have h₀ := (abs_nonneg _).trans he
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have sum (f g : ℕ → ℝ) (h : ∀ j < k, |f j-g j| ≤ k*(k*C*e)) :
      |∑ j ∈ range k, f j - ∑ j ∈ range k, g j| ≤ (k:ℝ)^3*C*e := by
    rw [←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_card_nsmul _ _ _ (fun j hj => h j (mem_range.mp hj)))
    rw [card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  constructor
  · apply sum
    intro j hj
    exact (term_move hx hy he hc (ha j) (hb j) hj).trans
      (le_mul_of_one_le_left (by have : 0 ≤ C := zero_le_one.trans hc; positivity) h₁)
  rw [poly_deriv,poly_deriv]
  apply sum
  intro j hj
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (by exact_mod_cast hj.le) (term_move hx hy he hc (ha j) (hb j) (by omega))
    (abs_nonneg _) (by positivity)

end

end Witsenhausen.Score.Search
