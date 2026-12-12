module
public import SolvedProblems.WitsenhausenOutput

/-! Rational bisection of a score sublevel test, with an explicit bound on the number of calls. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set

def rounds (B n : ℕ) := B^3 + 2 + height B n ^ 2 * 16

def bracket (B : ℕ) (test : ℚ → Bool) : ℕ → ℚ × ℚ
  | 0 => (-1,(B:ℚ)^3+1)
  | k+1 =>
    let y := bracket B test k
    let q := (y.1+y.2)/2
    if test q then (y.1,q) else (q,y.2)

theorem invariant (B : ℕ) (test : ℚ → Bool) (hl : test (-1) = false)
    (hu : test ((B:ℚ)^3+1) = true) (k : ℕ) :
    let y := bracket B test k
    test y.1 = false ∧ test y.2 = true ∧ y.2-y.1 = ((B:ℚ)^3+2)*(1/2:ℚ)^k := by
  induction k with
  | zero => exact ⟨hl,hu,by simp [bracket]; ring⟩
  | succ k ih =>
    obtain ⟨h₁,h₂,he⟩ := ih
    rw [bracket]
    dsimp only
    split
    next h => exact ⟨h₁,h,by dsimp; rw [pow_succ _ k]; linarith⟩
    next h => exact ⟨Bool.eq_false_iff.mpr h,h₂,by dsimp; rw [pow_succ _ k]; linarith⟩

theorem rounds_width (B n : ℕ) :
    ((B:ℚ)^3+2)*(1/2:ℚ)^rounds B n ≤ tauQ B n^16 := by
  have e : (B:ℚ)^3+2 ≤ 2^(B^3+2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := B^3+2)).le
  rw [rounds,pow_add,←mul_assoc,tauQ,←pow_mul]
  apply mul_le_of_le_one_left (by positivity)
  rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact e

theorem rounds_precision (B : ℕ) {p n : ℕ} (hp : n^2 < p) :
    rounds B n ≤ (B^3 + 2 + 64*(B+11)^2) * p := by
  have h₁ : (n+1)^2 ≤ 4*p := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  have h₂ : height B n ≤ (n+1)*(B+11) := by unfold height; nlinarith
  have h₃ := Nat.pow_le_pow_left h₂ 2
  rw [mul_pow] at h₃
  have he : B^3+2 ≤ (B^3+2)*p := Nat.le_mul_of_pos_right _ (by omega)
  unfold rounds
  nlinarith [Nat.mul_le_mul_right ((B+11)^2) h₁]

end Witsenhausen.Score.Search
