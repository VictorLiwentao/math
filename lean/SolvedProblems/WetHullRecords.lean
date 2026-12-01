module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace WetHull
open Set Finset Real

def running (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => B 0
  | n+1 => max (running B n) (B (n+1))

def record (B : ℕ → ℝ) (n : ℕ) := ∀ k≤n, B k ≤ B n
instance (B : ℕ → ℝ) (n : ℕ) : Decidable (record B n) := Classical.propDecidable _

theorem le_running (B : ℕ → ℝ) {n k : ℕ} (hk : k≤n) : B k ≤ running B n := by
  induction n with
  | zero => have h : k=0 := by omega
            subst k; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact (ih (Nat.le_of_lt_succ h)).trans (le_max_left ..)
    · exact le_max_right ..

theorem running_le (B : ℕ → ℝ) {n : ℕ} {v : ℝ} (h : ∀ k≤n, B k≤v) : running B n ≤ v := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact max_le (ih fun k hk => h k (by omega)) (h _ le_rfl)

theorem records_many (B : ℕ → ℝ) {q : ℝ} (hq : 0≤q) (hstep : ∀ k, B (k+1) ≤ B k+q)
    (n : ℕ) : running B n ≤ B 0 + q*((range n).filter fun k => record B (k+1)).card := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    by_cases isr : record B (n+1)
    · have old := le_running B (le_refl n)
      have hn := hstep n
      simp only [Finset.range_add_one,filter_insert,isr,if_true,Finset.mem_filter,Finset.mem_range,lt_irrefl,false_and,
        not_false_eq_true,card_insert_of_notMem,Nat.cast_add,Nat.cast_one,running]
      apply max_le <;> linarith
    · have keep : B (n+1) ≤ running B n := by
        unfold record at isr
        push_neg at isr
        obtain ⟨k,kle,hk⟩ := isr
        have ne : k≠n+1 := fun e => (e ▸ hk).false
        exact hk.le.trans (le_running B (by omega))
      simp only [Finset.range_add_one,filter_insert,isr,if_false,running,max_eq_left keep]
      exact ih

def dyadic (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹
def recordValue (w : ℕ → ℝ) (q : ℝ) (j : ℕ) := q*j + Real.log (w j)/Real.log 2

theorem dyadic_record_growth {q : ℝ} (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) {k j : ℕ}
    (hk : k≤j) (h : record (recordValue w q) j) :
    w k ≤ (2:ℝ)^(q*(j-k:ℕ))*w j := by
  have hz : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have H := h k hk
  unfold recordValue at H
  apply Real.log_le_log_iff (hw k) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hw j)) |>.mp
  rw [Real.log_mul (by positivity) (hw j).ne',Real.log_rpow (by norm_num : (0:ℝ)<2),Nat.cast_sub hk]
  have I := mul_le_mul_of_nonneg_right H hz.le
  simp only [add_mul,div_mul_cancel₀ _ hz.ne'] at I
  linarith

theorem dyadic_record_count {q : ℝ} (hq : 1<q) (w : ℕ → ℝ) (h0 : w 0 = 1)
    (hm : Antitone w) (hw : ∀ j, dyadic j ≤ w j) (n : ℕ) :
    (1-1/q)*n ≤ (((range n).filter fun k => record (recordValue w q) (k+1)).card:ℝ) := by
  have pos (j) : 0 < w j := lt_of_lt_of_le (by dsimp [dyadic]; positivity) (hw j)
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have step (k) : recordValue w q (k+1) ≤ recordValue w q k+q := by
    have le := div_le_div_of_nonneg_right (Real.log_le_log (pos _) (hm (Nat.le_succ k))) lg.le
    simp only [recordValue,Nat.cast_add,Nat.cast_one]; linarith
  have B := (le_running (recordValue w q) (le_refl n)).trans (records_many _ (by linarith : 0≤q) step n)
  have L := div_le_div_of_nonneg_right (Real.log_le_log (show 0 < dyadic n by dsimp [dyadic]; positivity) (hw n)) lg.le
  rw [dyadic,Real.log_inv,Real.log_pow,neg_div,mul_div_cancel_right₀ _ lg.ne'] at L
  simp only [recordValue,h0,Real.log_one,Nat.cast_zero,mul_zero,zero_div,add_zero,zero_add] at B
  apply (mul_le_mul_iff_left₀ (by linarith : 0<q)).mp
  rw [show (1-1/q)*(n:ℝ)*q = q*n-n by field_simp]
  linarith only [B,L]

end WetHull
