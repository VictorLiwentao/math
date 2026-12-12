module
public import SolvedProblems.WitsenhausenSearchOutput
public import SolvedProblems.WitsenhausenEnumerationBound

/-! Bounds for the enumerated types, coordinate dimension and bisection depth. No cost is assigned to the decision procedure. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {B n p : ℕ}

theorem types_count (B n f i k : ℕ) (hk : k ≤ M B n) :
    (types B n f i k).length ≤ (M B n+2)^(2*k-1) := by
  induction f generalizing i k with
  | zero => simp [types]
  | succ f ih =>
    rw [types]
    split
    next e => simp [e]
    next e =>
      by_cases h : k = 0
      · simp [h]
      rw [show 2*k-1 = (2*k-2)+1 by omega,pow_succ']
      apply Exact.flat_bound ((List.length_filter_le _ _).trans (by rw [List.length_range]; omega))
      intro j hj
      obtain ⟨hl,hr⟩ := List.mem_filter.mp hj
      have h₁ := List.mem_range.mp hl
      have h₂ : 0 < j := of_decide_eq_true hr
      rw [show 2*k-2 = (2*j-1) + (2*(k-j)-1) by omega,pow_add]
      apply Exact.flat_bound (ih i j (by omega))
      intro a _
      rw [List.length_map]
      exact ih _ _ (by omega)

theorem template_count (B n : ℕ) :
    (templates B n).length ≤ (M B n + 2)^(2*M B n) := by
  by_cases hm : M B n = 0
  · simp [templates,hm]
  unfold templates
  rw [show 2*M B n = (2*M B n-1)+1 by omega,pow_succ']
  apply Exact.flat_bound (by rw [List.length_range]; omega)
  intro k hk
  have h := List.mem_range.mp hk
  exact (types_count B n _ _ _ (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))

def linear (B : ℕ) := 2+1024*(32*B^2)^2*(B+11)^2

theorem piece_precision (hp : n^2 < p) : M B n + 2 ≤ linear B*p := by
  have h₁ : (n+1)^2 ≤ 4*p := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  have h₂ : height B n ≤ (n+1)*(B+11) := by unfold height; nlinarith
  have h₃ : height B n ^ 2 ≤ 4*p*(B+11)^2 := by
    apply (Nat.pow_le_pow_left h₂ 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ h₁
  unfold M rNat linear
  rw [mul_pow]
  nlinarith only [Nat.mul_le_mul_left (256*(32*B^2)^2) h₃,show 1 ≤ p by omega]

theorem precision_bounds (B : ℕ) (hp : 0 < p) :
    let n := Exact.levelQ p
    dim B n ≤ 3*linear B*p ∧ Box.depth B n ≤ 2*linear B*p ∧
    rounds B n ≤ (B^3 + 2 + 64*(B+11)^2)*p ∧
    (templates B n).length ≤ 2^(2*linear B*(linear B+1)*p*(Nat.log2 p+1)) := by
  intro n
  have h : n^2 < p := Exact.levelQ_lower hp
  have hm := piece_precision (B := B) h
  refine ⟨?_,?_,rounds_precision B h,?_⟩
  · unfold dim D M
    unfold M at hm
    rw [mul_assoc]
    omega
  · unfold Box.depth
    unfold M at hm
    rw [mul_assoc]
    omega
  have he : M B n+2 ≤ 2^((linear B+1)*(Nat.log2 p+1)) := by
    apply hm.trans
    apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n := linear B)).le
      (Nat.lt_log2_self (n := p)).le)
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  apply (template_count B n).trans
  apply le_trans (Nat.pow_le_pow_left he _)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ ((linear B+1)*(Nat.log2 p+1)) * (2*(linear B*p)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem rational_search {l s : ℚ} (hl : 0 < l) (hs : 0 < s) (p : ℕ) :
    let B := Exact.boxQ l s
    let n := Exact.levelQ p
    ∀ test, Correct (Exact.rationalInputs B l s) n test →
      ∃ out, run B n test = some out ∧ Guarantee l s B n p (Exact.normalization B n) out :=
  fun _ ht => run_correct (Exact.boxQ_spec hl hs) _ (Exact.levelQ_upper p) ht

end Witsenhausen.Score.Search
