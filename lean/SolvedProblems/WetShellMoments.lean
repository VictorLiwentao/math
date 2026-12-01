module
public import SolvedProblems.WetShellMixture
@[expose] public section
noncomputable section
namespace WetHull.Shell
open MeasureTheory Filter Set
open scoped ENNReal Topology
theorem rotation (U : Plane ≃ₗᵢ[ℝ] Plane) : law.map U = law := by
  rw [law_density]
  ext A ha
  rw [Measure.map_apply U.continuous.measurable ha,withDensity_apply _ (U.continuous.measurable ha),withDensity_apply _ ha]
  have m : Measurable (fun x => ENNReal.ofReal (density x)) := density_smooth.continuous.measurable.ennreal_ofReal
  have hp := U.measurePreserving.setLIntegral_comp_preimage ha m
  simpa only [Function.comp_apply,radial (U.norm_map _)] using hp
theorem all_moments (m : ℕ) : Integrable (fun x : Plane => ‖x‖^m) law := by
  let g := fun x : Plane => ‖x‖^m
  have gm : Measurable g := continuous_norm.measurable.pow_const m
  have nn (x : Plane) : 0≤g x := pow_nonneg (norm_nonneg _) _
  have hb (ν : Measure Plane) [IsProbabilityMeasure ν] (k : ℕ) (ub : ∀ᵐ x ∂ν,‖x‖≤3*radius k) :
      Integrable g ν ∧ (∫ x,‖g x‖ ∂ν)≤(3*radius k)^m := by
    have bd : ∀ᵐ x ∂ν,‖g x‖≤(3*radius k)^m := ub.mono (fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nn _)];exact pow_le_pow_left₀ (norm_nonneg _) hx _)
    have hi := Integrable.of_bound gm.aestronglyMeasurable _ bd
    exact ⟨hi,by simpa using integral_mono_ae hi.norm (integrable_const ((3*radius k)^m)) bd⟩
  have hmain (k : ℕ) := hb (mainLaw k) k ((main_ae k).mono (fun _ hh => by linarith [hh.2,htiny k,radius_four k]))
  have hbridge (k : ℕ) := hb (bridgeLaw k) k (bridge_ae k)
  have im (k : ℕ) := (hmain k).1.smul_measure (c:=ENNReal.ofReal (a k)) ENNReal.ofReal_ne_top
  have ib (k : ℕ) := (hbridge k).1.smul_measure (c:=ENNReal.ofReal (a (k+1))) ENNReal.ofReal_ne_top
  apply integrable_sum_measure (fun k => (im k).add_measure (ib k))
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _ ((moment_summable m).mul_left (2/Z))
  intro k
  rw [integral_add_measure (im k).norm (ib k).norm,integral_smul_measure,integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (a_pos _).le,smul_eq_mul]
  have hal : a (k+1)≤a k := div_le_div_of_nonneg_right (by linarith [weight_halving k,weight_pos k]) Zpos.le
  have rad : 0≤(3*radius k)^m := pow_nonneg (by linarith [radius_four k]) _
  calc
    _ ≤ (a k+a (k+1))*(3*radius k)^m := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmain k).2 (a_pos _).le) (mul_le_mul_of_nonneg_left (hbridge k).2 (a_pos _).le)
    _ ≤ (2*a k)*(3*radius k)^m := mul_le_mul_of_nonneg_right (by linarith) rad
    _ = _ := by unfold a;ring
end WetHull.Shell
