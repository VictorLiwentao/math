module

public import SolvedProblems.SharpRadiusSections

/-! Interpolate the closed endpoint along a ray. The section bound below
uses only log-concavity. It is distinct from the dimension-dependent
power profile in the manuscript. -/
@[expose] public section
noncomputable section
namespace IsotropicRadius
open Real Metric Set

/-- The relative density profile on the entire closed ball. -/
theorem radial_profile {n : ℕ} {f : Space (n+1) → ℝ}
    (hf : IsotropicDensity (n+1) f) (x : Space (n+1)) (hx : ‖x‖ ≤ √3) :
    exp (-(level (n+1) * ‖x‖ / √3)) ≤ f x / f 0 := by
  have hr : 0 < √3 := by positivity
  by_cases hz : x = 0
  · simp [hz, hf.mode_pos.ne']
  have hn := norm_pos_iff.mpr hz
  let y := (√3 / ‖x‖) • x
  let t := ‖x‖ / √3
  have yn : ‖y‖ = √3 := by
    simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn)]
    exact div_mul_cancel₀ _ hn.ne'
  have hy : y ∈ K f (√3) (level (n+1)) :=
    ⟨by simp [mem_closedBall, yn], by simpa [mul_comm] using relative_bound hf y yn.le⟩
  have ht : t ≤ 1 := (div_le_one hr).mpr hx
  have hc := level_combo hf hy (center_level hf hr.le (le_refl 0))
    (div_pos hn hr).le (sub_nonneg.mpr ht) (show t + (1-t) = 1 by ring)
  have ty : t • y = x := by
    unfold y
    rw [smul_smul, show t * (√3 / ‖x‖) = 1 by
      rw [div_mul_div_cancel₀ hr.ne', div_self hn.ne'], one_smul]
  apply (le_div_iff₀ hf.mode_pos).mpr
  have hh := hc.2
  change f 0 * exp (-(t * level (n+1) + (1-t) * 0)) ≤ f (t • y + (1-t) • (0 : Space (n+1))) at hh
  rw [ty, smul_zero, add_zero, mul_zero, add_zero,
    show t * level (n+1) = level (n+1) * ‖x‖ / √3 by unfold t; ring, mul_comm] at hh
  exact hh

end IsotropicRadius
namespace RadiusSections
open IsotropicRadius MeasureTheory Real Set

/-- The exponential lower envelope for the ratio to the central section. -/
theorem relative_section {n k : ℕ} {K : Set (Space (n+1) × Space k)}
    (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ p ∈ K, -p ∈ K)
    (vol : volume.real K = 1) {L : ℝ} (hL : 0 < L) (isot : BodyIsotropy K L)
    (y : Space (n+1)) (hy : ‖y‖ ≤ √3 * L) :
    exp (-(level (n+1) * (‖y‖ / L) / √3)) ≤ sectionVolume K y / sectionVolume K 0 := by
  have hn : ‖L⁻¹ • y‖ = ‖y‖ / L := by
    simp [norm_smul, abs_of_pos hL, div_eq_mul_inv, mul_comm]
  have h := radial_profile (section_density ck cv sym vol hL isot) (L⁻¹ • y)
    (by rw [hn]; exact (div_le_iff₀ hL).mpr hy)
  rw [hn, normalizedSection, normalizedSection, smul_zero, smul_smul, mul_inv_cancel₀ hL.ne',
    one_smul, mul_div_mul_left _ _ (pow_ne_zero _ hL.ne')] at h
  exact h

end RadiusSections
