module

public import Statements.MicroscopicStabilityClaim
public import Mathlib.Tactic.Ring

public section
namespace MicroscopicWeighting

theorem coercive_stability : stability := by
  intro V _ _ A B b d v w c η ε hc hη hε coercive av bw forms loads
  let h := v - w
  have identity : A h h = (B w h - A w h) + (d h - b h) := by
    calc
      A h h = A v h - A w h := congrArg (fun L : V →ₗ[ℝ] ℝ => L h) (map_sub A v w)
      _ = _ := by rw [av h, bw h]; ring
  have estimate : c * ‖h‖ ^ 2 ≤ (η * ‖w‖ + ε) * ‖h‖ := by
    calc
      c * ‖h‖ ^ 2 ≤ A h h := coercive h
      _ = _ := identity
      _ ≤ |B w h - A w h| + |d h - b h| := add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ _ := by simpa only [add_mul] using add_le_add (forms h) (loads h)
  by_cases hz : ‖h‖ = 0
  · change ‖h‖ ≤ _
    rw [hz]
    exact div_nonneg (add_nonneg (mul_nonneg hη (norm_nonneg w)) hε) hc.le
  · have pos := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hz)
    apply (le_div_iff₀ hc).2
    rw [pow_two, ← mul_assoc] at estimate
    simpa only [mul_comm c] using (le_of_mul_le_mul_right estimate pos)

end MicroscopicWeighting
