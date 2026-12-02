module

public import SolvedProblems.EmpiricalEntropyCardinality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Filter Asymptotics

theorem positive_Q (N : ℕ) : 0<Q N := by
  let z := asPrimePart N 0 (by simp) (by simp)
  exact Fintype.card_pos_iff.mpr ⟨z⟩

/-- Explicit version of the unrestricted combinatorial encoding error in the
first theorem. Natural logs, all sample sizes at least two. -/
theorem log_gap (N : ℕ) (hn : 2≤N) :
    0 ≤ Real.log (sigma N)-Real.log (Q N) ∧
    Real.log (sigma N)-Real.log (Q N) ≤ 8 * (N:ℝ)^(1/3:ℝ) * Real.log (2*N) := by
  let y := (N:ℝ)^(1/3:ℝ)
  let k := ⌈y⌉₊
  let L := Real.log (2*N)
  have nr : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have y1 : 1≤y := Real.one_le_rpow nr (by norm_num)
  have y3 : y^3=N := by
    dsimp [y]; rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]; norm_num
  have ky : y≤k := Nat.le_ceil _
  have kp : 0<k := by by_contra! le; rw [Nat.eq_zero_of_le_zero le] at ky; norm_num at ky; linarith
  have ku : (k:ℝ)<y+1 := Nat.ceil_lt_add_one (by linarith)
  have root : N≤k^3 := by
    exact_mod_cast (show (N:ℝ)≤(k:ℝ)^3 by rw [←y3]; exact pow_le_pow_left₀ (by linarith) ky 3)
  have qp : (0:ℝ)<Q N := by exact_mod_cast positive_Q N
  have lb := prime_lower N (by omega)
  have sg : (0:ℝ)<sigma N := qp.trans_le (by exact_mod_cast lb)
  refine ⟨sub_nonneg.mpr (Real.log_le_log qp (by exact_mod_cast lb)),?_⟩
  have le : (sigma N:ℝ)≤((N:ℝ)+1)^k * (((N:ℝ)^2+1)^(k+1)*(Q N:ℝ)) := by
    exact_mod_cast record_upper N k (by omega) kp root
  have log := Real.log_le_log sg le
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) qp.ne',
    Real.log_pow,Real.log_pow] at log
  have l0 : 0≤L := Real.log_nonneg (by nlinarith)
  have small : Real.log ((N:ℝ)+1) ≤ L := Real.log_le_log (by positivity) (by nlinarith)
  have big : Real.log ((N:ℝ)^2+1) ≤ 2*L := by
    calc
      _ ≤ Real.log (((2:ℝ)*N)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  change _ ≤ 8*y*L
  push_cast at log
  have ka : (k:ℝ)≤2*y := by linarith
  have kb : (k:ℝ)+1≤3*y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left small (show 0≤(k:ℝ) by positivity),
    mul_le_mul_of_nonneg_left big (show 0≤(k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right ka l0,mul_le_mul_of_nonneg_right kb l0]

theorem log_gap_bigO :
    (fun N : ℕ => Real.log (sigma N)-Real.log (Q N)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^(1/3:ℝ)*Real.log (2*N)) := by
  apply Asymptotics.IsBigO.of_bound (8:ℝ)
  filter_upwards [eventually_ge_atTop 2] with N hn
  have p := log_gap N hn
  rw [Real.norm_eq_abs,abs_of_nonneg p.1,Real.norm_eq_abs]
  exact p.2.trans (by rw [mul_assoc]; gcongr; exact le_abs_self _)

end EmpiricalEntropy
