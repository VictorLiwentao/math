module

public import SolvedProblems.InformationLimitCurvature
public import SolvedProblems.InformationLimitLaw

@[expose] public section
noncomputable section
namespace InformationFluctuations
open Real Filter Topology MeasureTheory
def rootDim (n : ℕ) := sqrt ((n:ℝ)+1)
def shortStep (n : ℕ) := (rootDim n)⁻¹
theorem rootDim_pos (n : ℕ) : 0<rootDim n := by unfold rootDim; positivity
theorem rootDim_sq (n : ℕ) : (rootDim n)^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
theorem shortStep_pos (n : ℕ) : 0<shortStep n := inv_pos.mpr (rootDim_pos n)
theorem shortStep_limit : Tendsto shortStep atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
def profileWidth (n : ℕ) (H : ℝ→ℝ) (z : ℝ) := 1+shortStep n*z+(shortStep n)^2*H z
def profileWeight (n : ℕ) (H : ℝ→ℝ) (z : ℝ) :=
  exp (-(rootDim n*z))*(max (profileWidth n H z) 0)^(n+1)

theorem exponent_cancel (n : ℕ) (z u : ℝ) :
    exp (-(rootDim n*z)) * (exp (shortStep n*z+(shortStep n)^2*u))^(n+1) = exp u := by
  rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1
  rw [Nat.cast_succ,←rootDim_sq n,shortStep]
  field_simp [(rootDim_pos n).ne'];ring

theorem profile_weight_limit (H : ℝ→ℝ) (z : ℝ) :
    Tendsto (fun n => profileWeight n H z) atTop (𝓝 (exp (H z-z^2/2))) := by
  let v := H z-z^2/2
  have compare (a : ℝ) :
      Tendsto (fun n => (exp (shortStep n*z+(shortStep n)^2*a)-1-shortStep n*z)/(shortStep n)^2) atTop (𝓝 (a+z^2/2)) :=
    InformationLimits.exp_quadratic_limit shortStep_limit (fun n => (shortStep_pos n).ne') tendsto_const_nhds z
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,hb'⟩ : ∃ a<v,b<exp a := by
      obtain ⟨a,ha,hb'⟩ := (Real.continuous_exp.continuousAt.continuousWithinAt (s:=Set.Iio v)).tendsto.eventually_const_lt hb |>.and self_mem_nhdsWithin |>.exists
      exact ⟨a,hb',ha⟩
    have hl : a+z^2/2 < H z := by dsimp [v] at ha;linarith
    filter_upwards [(compare a).eventually_lt_const hl] with n hn
    have step := (div_lt_iff₀ (sq_pos_of_pos (shortStep_pos n))).mp hn
    have h : exp (shortStep n*z+(shortStep n)^2*a) ≤ max (profileWidth n H z) 0 :=
      (show _ ≤ profileWidth n H z by unfold profileWidth;linarith).trans (le_max_left _ _)
    apply hb'.trans_le
    rw [←exponent_cancel n z a];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h _) (exp_pos _).le
  · intro b hb
    obtain ⟨a,ha,hb'⟩ : ∃ a>v,exp a<b := by
      obtain ⟨a,ha,hb'⟩ := (Real.continuous_exp.continuousAt.continuousWithinAt (s:=Set.Ioi v)).tendsto.eventually_lt_const hb |>.and self_mem_nhdsWithin |>.exists
      exact ⟨a,hb',ha⟩
    have hl : H z < a+z^2/2 := by dsimp [v] at ha;linarith
    filter_upwards [(compare a).eventually_const_lt hl] with n hn
    have step := (lt_div_iff₀ (sq_pos_of_pos (shortStep_pos n))).mp hn
    have h : max (profileWidth n H z) 0 ≤ exp (shortStep n*z+(shortStep n)^2*a) :=
      max_le (by unfold profileWidth;linarith) (exp_pos _).le
    apply lt_of_le_of_lt _ hb'
    rw [←exponent_cancel n z a];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) h _) (exp_pos _).le

theorem profile_weight_bound (n : ℕ) (H : ℝ→ℝ) (z : ℝ) : profileWeight n H z ≤ exp (H z) := by
  rw [←exponent_cancel n z (H z)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (exp_pos _).le
  unfold profileWidth
  linarith only [Real.add_one_le_exp (shortStep n*z+(shortStep n)^2*H z)]

end InformationFluctuations
