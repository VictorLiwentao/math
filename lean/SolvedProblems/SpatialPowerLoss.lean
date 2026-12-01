module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set
open scoped InnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def loss (p : ℝ) (w z : Space d) : ℝ := ‖z‖^p + ‖z‖^(p-1)*⟪w,z⟫_ℝ

def objective (P : Measure (Space d)) (p : ℝ) (w c : Space d) :=
  ∫ z, loss p w (z-c)-loss p w z ∂P

def transverse (w z : Space d) := ‖z‖^2-⟪w,z⟫_ℝ^2

theorem inner_bound {w : Space d} (hw : ‖w‖≤1) (z : Space d) : |⟪w,z⟫_ℝ|≤‖z‖ :=
  (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg z))

theorem transverse_nonneg {w : Space d} (hw : ‖w‖≤1) (z : Space d) : 0≤transverse w z := by
  have h := inner_bound hw z
  unfold transverse
  nlinarith [sq_abs ⟪w,z⟫_ℝ, mul_self_le_mul_self (abs_nonneg _) h]

theorem transverse_pair {w : Space d} (hw : ‖w‖≤1) (x y : Space d) :
    transverse w (x-y) ≤ 2*transverse w x + 2*transverse w y := by
  have h := transverse_nonneg hw (x+y)
  unfold transverse at *
  rw [norm_add_sq_real,inner_add_right] at h
  rw [norm_sub_sq_real,inner_sub_right]
  nlinarith only [h]

theorem rpow_step {a q : ℝ} (ha : 0≤a) (hq : 0≤q) : a^(q+1) = a^q*a := by
  rw [Real.rpow_add_of_nonneg ha hq zero_le_one,Real.rpow_one]

theorem loss_factor {p : ℝ} (hp : 1≤p) (w z : Space d) :
    loss p w z = ‖z‖^(p-1)*(‖z‖+⟪w,z⟫_ℝ) := by
  unfold loss
  have h := rpow_step (norm_nonneg z) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem loss_bounds {p : ℝ} (hp : 1≤p) {w : Space d} (hw : ‖w‖≤1) (z : Space d) :
    0≤loss p w z ∧ loss p w z≤2*‖z‖^p := by
  have h := abs_le.mp (inner_bound hw z)
  have hn := Real.rpow_nonneg (norm_nonneg z) (p-1)
  have hpow := rpow_step (norm_nonneg z) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at hpow
  rw [loss_factor hp,hpow]
  exact ⟨mul_nonneg hn (by linarith),by nlinarith [mul_le_mul_of_nonneg_left h.2 hn]⟩

theorem loss_transverse {p : ℝ} (hp : 2≤p) (w z : Space d) :
    ‖z‖^(p-2)*transverse w z ≤ 2*loss p w z := by
  rw [loss_factor (by linarith : 1≤p)]
  have h := rpow_step (norm_nonneg z) (sub_nonneg.mpr hp)
  rw [show p-2+1=p-1 by ring] at h
  rw [h]; unfold transverse
  nlinarith [mul_nonneg (Real.rpow_nonneg (norm_nonneg z) (p-2)) (sq_nonneg (‖z‖+⟪w,z⟫_ℝ))]

theorem pow_lipschitz {q a b L : ℝ} (hq : 1≤q) (ha : 0≤a) (hb : 0≤b) (haL : a≤L) (hbL : b≤L) :
    |a^q-b^q| ≤ (q*L^(q-1))*|a-b| := by
  apply (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x : ℝ => x^q) (f':=fun x : ℝ => q*x^(q-1))
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hq)).hasDerivWithinAt) _ ⟨hb,hbL⟩ ⟨ha,haL⟩
  intro x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)

end SpatialPowerQuantiles
