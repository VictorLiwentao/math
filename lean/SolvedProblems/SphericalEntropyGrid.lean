module

public import SolvedProblems.SphericalEntropySurface
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Finset

namespace SphericalEntropy

abbrev GridIndex (s t : ℕ) := Fin s → Fin (t+1)
def base (s t : ℕ) : ℝ := 2 * ((s:ℝ)+1) * ((t:ℝ)+1)
noncomputable def gridCoord (s : ℕ) {t : ℕ} (j : Fin (t+1)) : ℝ := j.val/base s t

theorem base_one (s t : ℕ) : 1≤base s t := by
  unfold base
  nlinarith [Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) t,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) t)]

theorem gridCoord_nonneg {s t} (j : Fin (t+1)) : 0≤gridCoord s j := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (base_one ..))

theorem gridCoord_small {s t} (j : Fin (t+1)) : gridCoord s j ≤ 1/((s:ℝ)+1) := by
  unfold gridCoord base
  have hj : (j.val:ℝ)≤t := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ)≤(s:ℝ)+1),Nat.cast_nonneg (α:=ℝ) t,
    Nat.cast_nonneg (α:=ℝ) s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) t)]

theorem gridCoord_le_one {s t} (j : Fin (t+1)) : gridCoord s j≤1 := (gridCoord_small j).trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) s]))

theorem gridCoord_sep {s t} {i j : Fin (t+1)} (h : i≠j) : (base s t)⁻¹ ≤ |gridCoord s i-gridCoord s j| := by
  have hh : 1≤|(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne h with hl|hl
    · have hz : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hl)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hz : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hl)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hb := (zero_lt_one.trans_le (base_one s t))
  unfold gridCoord
  rw [←sub_div,abs_div,abs_of_pos hb,←one_div]
  exact div_le_div_of_nonneg_right hh hb.le

theorem grid_norm_sq {s t} (p : GridIndex s t) : ∑ i, (gridCoord s (p i))^2 ≤ 1 := by
  have h : ∀ i, (gridCoord s (p i))^2≤1/((s:ℝ)+1) := fun i =>
    (show (gridCoord s (p i))^2≤gridCoord s (p i) by
      rw [sq]
      exact mul_le_of_le_one_right (gridCoord_nonneg _) (gridCoord_le_one _)).trans (gridCoord_small _)
  apply (Finset.sum_le_sum fun i _ => h i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
  linarith

noncomputable def gridPoint {s t} (p : GridIndex s t) : Sphere s := by
  let r := Real.sqrt (1-∑ i, (gridCoord s (p i))^2)
  let v : Ambient s := WithLp.toLp 2 (Fin.lastCases r fun i => gridCoord s (p i))
  refine ⟨v,mem_sphere_zero_iff_norm.mpr ?_⟩
  have hn := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_castSucc] at hn
  have he : ‖v‖^2=1 := by
    simp [v,Real.norm_eq_abs,sq_abs,r,Real.sq_sqrt (sub_nonneg.mpr (grid_norm_sq p))] at hn
    change ‖v‖=1 ∨ ‖v‖ = -1 at hn
    rcases hn with h|h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg v]

@[simp] theorem gridPoint_coord {s t} (p : GridIndex s t) (i : Fin s) : (gridPoint p).val i.castSucc=gridCoord s (p i) := by
  simp [gridPoint]

end SphericalEntropy
