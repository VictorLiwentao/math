import DMM.AnalyticParts
import Mathlib.Geometry.Manifold.SmoothApprox

/-! Continuous coefficients on the target line. Approximation occurs
only on the line, so the common differential on the source surface is
unchanged at every stage. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
variable {z c φ : Test} {W : ℂ → ℂ}

def row (z c : Test) (W : ℂ → ℂ) (a b : Patch) (φ : Test) (x : Patch) :=
  flux z c W a x * dz b φ x

lemma row_scale (z c : Test) (W : ℂ → ℂ) (a b : Patch) (φ : Test) (x : Patch) :
    row z c W a b φ x = W (z x) * row z c (fun _ => 1) a b φ x := by
  simp [row,flux,mul_assoc]

variable (hz : ∀ x ∈ tsupport φ, ContDiffAt ℂ 2 z x)
  (hc : ∀ x ∈ tsupport φ, ContDiffAt ℂ 1 c x)
  (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
include hz hc hφ hs

lemma row_int (hW : Continuous W) (a b : Patch) :
    Integrable (row z c W a b φ) volume := by
  have f : ∀ x ∈ tsupport φ, ContinuousAt (flux z c W a) x := by
    intro x hx
    exact ((hW.continuousAt.comp (hz x hx).continuousAt).mul
      (grad_smooth (hz x hx) a).continuousAt).mul
      (conjCLE.continuous.continuousAt.comp (hc x hx).continuousAt)
  have h := right_int f hφ hs
  have e : row z c W a b φ = fun x => flux z c W a x * fderiv ℝ φ x b -
      I * (flux z c W a x * fderiv ℝ φ x (I • b)) := by
    funext x
    unfold row dz
    ring
  rw [e]
  exact (h b).sub ((h (I • b)).const_mul I)

lemma row_smooth (hW : ContDiff ℝ 1 W) (a b : Patch) :
    (∫ x, row z c W a b φ x) = ∫ x, row z c W b a φ x := by
  have sm (a : Patch) (x : Patch) (hx : x ∈ tsupport φ) :=
    flux_smooth (hz x hx) (hc x hx) hW a
  unfold row
  rw [dz_parts (sm a) hφ hs,dz_parts (sm b) hφ hs]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change dz b (flux z c W a) x * φ x = dz a (flux z c W b) x * φ x
  by_cases h : φ x = 0
  · rw [h,mul_zero,mul_zero]
  have hx := subset_tsupport φ (show x ∈ support φ from h)
  rw [flux_comm (hz x hx) (hc x hx) hW]

theorem row_comm (hW : Continuous W) (a b : Patch) :
    (∫ x, row z c W a b φ x) = ∫ x, row z c W b a φ x := by
  choose V hV he _ using fun n : ℕ =>
    hW.exists_contDiff_approx 1 (continuous_const (y := 1/((n:ℝ)+1))) (fun _ => by positivity)
  have cv (w : ℂ) : Tendsto (fun n => V n w) atTop (𝓝 (W w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (he n w).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have lim (a b : Patch) :
      Tendsto (fun n => ∫ x, row z c (V n) a b φ x) atTop (𝓝 (∫ x, row z c W a b φ x)) := by
    have hi := row_int hz hc hφ hs hW a b
    have hj := row_int hz hc hφ hs (continuous_const (y := (1:ℂ))) a b
    apply tendsto_integral_of_dominated_convergence _ (fun n =>
      (row_int hz hc hφ hs (hV n).continuous a b).aestronglyMeasurable) (hi.norm.add hj.norm)
    · intro n
      apply Eventually.of_forall
      intro x
      change ‖row z c (V n) a b φ x‖ ≤ ‖row z c W a b φ x‖ + ‖row z c (fun _ => 1) a b φ x‖
      rw [row_scale z c (V n),row_scale z c W,norm_mul,norm_mul]
      have hk : ‖V n (z x)‖ ≤ ‖W (z x)‖ + 1 := by
        have u := dist_triangle (V n (z x)) (W (z x)) 0
        rw [dist_zero_right,dist_zero_right] at u
        have v : 1 / ((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
        linarith [he n (z x)]
      simpa [add_mul] using mul_le_mul_of_nonneg_right hk
        (norm_nonneg (row z c (fun _ => 1) a b φ x))
    · apply Eventually.of_forall
      intro x
      simp only [row,flux,Pi.mul_apply,Function.comp_apply]
      exact (((cv (z x)).mul_const _).mul_const _).mul_const _
  exact tendsto_nhds_unique (lim a b) ((lim b a).congr'
    (Eventually.of_forall fun n => row_smooth hz hc hφ hs (hV n) b a))

end DMM.BT
