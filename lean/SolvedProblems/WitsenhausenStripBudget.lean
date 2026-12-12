module
public import SolvedProblems.WitsenhausenStrips

/-! The specified coordinate accuracy and strip count suffice for the final cost certificate. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {B n k : ℕ} {lam σ : ℝ} {a b : ℝ → ℝ}

def xiQ (B n : ℕ) := (1/2:ℚ)^(256*rNat B n^2)
noncomputable def xi (B n : ℕ) := (xiQ B n:ℝ)

theorem xi_pos (B n : ℕ) : 0 < xi B n := by unfold xi xiQ; positivity

theorem xi_le (box : ParameterBox lam σ B) (n : ℕ) : xi B n ≤ tau B n^128 := by
  have h : height B n ≤ rNat B n := by
    have hB : 0 < B := by exact_mod_cast box.pos
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [xi,xiQ,tau_eq,←pow_mul]
  push_cast
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  nlinarith [Nat.pow_le_pow_left h 2]

theorem strip_budget (box : ParameterBox lam σ B) (hk : k ≤ M B n) :
    let R := radius B n
    2*R*(2*R*tau B n^128 + k*(2*(R*xi B n))) ≤ (tau B n^56)^2 := by
  let R := radius B n
  let t := tau B n
  have h₁ : 64 ≤ R := (radius_large box (radius_bounds box n).1).1
  have h₂ : 0 < R := by linarith
  have ht : 0 < t := tau_pos _ _
  have hc : (k:ℝ) ≤ 256*R^2 := by
    unfold R
    rw [←rNat_eq]
    unfold M at hk
    exact_mod_cast hk
  have hm : 4*(1+256*R^2) ≤ 1028*R^2 := by nlinarith
  have hξ := xi_pos B n
  have he : 1028*(R*t)^4*t^12 ≤ 1 := by
    apply le_trans (b := 1028*1^4*(1/4:ℝ)^12)
    · gcongr
      · exact radius_scale B n
      exact tau_small B n
    norm_num
  calc
    _ ≤ 2*R*(2*R*t^128 + 256*R^2*(2*(R*t^128))) := by
      gcongr
      exact xi_le box n
    _ = 4*(1+256*R^2)*(R^2*t^128) := by ring
    _ ≤ 1028*R^2*(R^2*t^128) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (1028*(R*t)^4*t^12)*(t^56)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) he

/-- Approximation is only required off the breakpoint strips. -/
theorem rounded_pair (box : ParameterBox lam σ B) (r : Inputs lam σ B)
    {p : ℕ} (hp : p ≤ (n+1)^2) (ha : Relaxed B n a) (hb : Relaxed B n b)
    (hv : risk lam σ B n a ≤ (value lam σ).toReal + 4*tau B n^16)
    (x : Fin k → ℝ) (hk : k ≤ M B n)
    (he : ∀ t ∈ window B n, (∀ i, radius B n*xi B n < |t-x i|) → |b t-a t| ≤ tau B n^128) :
    cost lam σ (encode (radius B n) b) (finiteDecoder B n (r.c n) b) ≤
      value lam σ + ENNReal.ofReal ((1/2:ℝ)^p) := by
  have hr : 0 ≤ radius B n := by unfold radius; positivity
  exact rounded_cost box r hv hb hp ((strip_squared hr hb.measurable ha.measurable hb.mono ha.mono
    (mul_nonneg hr (xi_pos B n).le) (pow_nonneg (tau_pos B n).le _) x he).trans (strip_budget box hk))

end Witsenhausen.Score.Search
