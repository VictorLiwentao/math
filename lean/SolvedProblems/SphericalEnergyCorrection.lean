module

public import SolvedProblems.SphericalEnergyScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace SphericalEntropy
open Real Filter
noncomputable section

/-- Every equally weighted configuration on the sphere of intrinsic dimension
s obeys this lower bound. The constant is uniform in the configuration. -/
theorem pair_lower_rate {s : ℕ} (hs : 0<s) {α : ℝ} (ha : 0<α) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ X : Fin (N+1) → Sphere s,
      exp (-C*((N+1:ℝ)^((s:ℝ)⁻¹))*log (N+1)) ≤ energyGap α X := by
  let A := amplitude s α
  let L : ℝ := lossPower s
  have hL : 0<L := by dsimp [L,lossPower]; positivity
  have hA : 1≤A := by
    dsimp [A,amplitude]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (inv_pos.mpr ha).le, Nat.cast_nonneg (α:=ℝ) s,inv_pos.mpr ha]
  have ls : 0<(s:ℝ) := by exact_mod_cast hs
  have s1 : 1≤(s:ℝ) := by exact_mod_cast hs
  have logA := log_nonneg (show 1≤2*A by linarith)
  let C := 2*L*s*(log (2*A)+1)+α
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have grows : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp grows).eventually_ge_atTop 1] with N hg
  let n : ℝ := N+1
  let v := n^((s:ℝ)⁻¹)
  let t := ⌊v⌋₊
  change 1≤log n at hg
  have hn : 1≤n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hv : 1≤v := one_le_rpow hn (inv_pos.mpr ls).le
  have small : v≤n := by
    calc v ≤ n^(1:ℝ) := rpow_le_rpow_of_exponent_le hn (inv_le_one_of_one_le₀ s1)
         _ = n := rpow_one n
  have tpos : 0<(t:ℝ)+1 := by positivity
  have tl : (t:ℝ)+1≤2*v := by linarith [Nat.floor_le (zero_le_one.trans hv)]
  have size : N+1<(t+1)^s := by
    have h := pow_lt_pow_left₀ (Nat.lt_floor_add_one v) (zero_le_one.trans hv) hs.ne'
    rw [show v^s=n from rpow_inv_natCast_pow (by linarith) hs.ne'] at h
    dsimp [n] at h
    exact_mod_cast h
  have logup : log (A*((t:ℝ)+1)) ≤ (log (2*A)+1)*log n := by
    calc log (A*((t:ℝ)+1)) ≤ log ((2*A)*n) := log_le_log (mul_pos (by linarith) tpos) (by nlinarith [mul_le_mul_of_nonneg_left tl (by linarith : 0≤A),mul_le_mul_of_nonneg_left small (by linarith : 0≤A)])
         _ = log (2*A)+log n := log_mul (by positivity) (by linarith)
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hg logA]
  have m := mul_le_mul tl logup (log_nonneg (one_le_mul_of_one_le_of_one_le hA (by linarith [Nat.cast_nonneg (α:=ℝ) t]))) (by linarith)
  have m' := mul_le_mul_of_nonneg_left m (mul_nonneg hL.le ls.le)
  have a' := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hv hg) ha.le
  intro X
  apply le_trans _ (grid_lower hs ha X size)
  apply exp_le_exp.mpr
  change -C*v*log n ≤ -(L*((s*(t+1):ℕ):ℝ))*log (A*((t:ℝ)+1)) - α
  dsimp [C]
  push_cast
  linarith only [m',a']

/-- The exponential rate printed in Lu–Steinerberger v2, Theorem 5, is
impossible in intrinsic dimension above one, even with a fixed prefactor. -/
theorem printed_rate_impossible {s : ℕ} (hs : 1<s) {α : ℝ} (ha : 0<α)
    {c : ℝ} (hc : 0<c) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : Fin (N+1) → Sphere s,
      K*exp (-c*(N+1)*log (N+1)) < energyGap α X := by
  obtain ⟨C,hC,lower⟩ := pair_lower_rate (by omega : 0<s) ha
  have grows : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ls : 1<(s:ℝ) := by exact_mod_cast hs
  have hp : 0<1-(s:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ls)
  let M := max 1 K
  have m1 : 1≤M := le_max_left .. 
  filter_upwards [lower, ((tendsto_rpow_atTop hp).comp grows).eventually_gt_atTop (2*C/c),
      grows.eventually_gt_atTop (2*log M/c), (tendsto_log_atTop.comp grows).eventually_ge_atTop 1] with N lb hpow hM hlog X
  let n : ℝ := N+1
  change 2*C/c<n^(1-(s:ℝ)⁻¹) at hpow
  change 2*log M/c<n at hM
  change 1≤log n at hlog
  have hn : 0<n := by dsimp [n]; positivity
  have pr := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hpow) (rpow_pos_of_pos hn (s:ℝ)⁻¹)
  have pq : n^(1-(s:ℝ)⁻¹)*n^((s:ℝ)⁻¹)=n := by
    rw [←rpow_add hn,sub_add_cancel,rpow_one]
  rw [mul_right_comm (n^(1-(s:ℝ)⁻¹)) c,pq] at pr
  have pr' := mul_lt_mul_of_pos_right pr (by linarith : 0<log n)
  have Mp := (div_lt_iff₀ hc).mp hM
  have Ml := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le hn.le)
  apply lt_of_lt_of_le _ (lb X)
  change K*exp (-c*n*log n) < exp (-C*(n^((s:ℝ)⁻¹))*log n)
  calc K*exp _ ≤ M*exp _ := mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le
       _ = exp (log M+(-c*n*log n)) := by rw [exp_add,exp_log (by linarith : 0<M)]
       _ < _ := exp_lt_exp.mpr (by linarith only [pr',Mp,Ml])

end
end SphericalEntropy
