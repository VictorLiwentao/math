module

public import SolvedProblems.ProcessInformationGeometry
public import SolvedProblems.InformationCenteredConvergence

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def latentWeight (x : ℝ) := trunc.indicator (fun z : ℝ => exp (-(z^2/2))) x
def latent := densityMeasure (normalizedDensity latentWeight)

theorem weight_meas : Measurable latentWeight := (by fun_prop : Measurable (fun z : ℝ => exp (-(z^2/2)))).indicator measurableSet_Icc
theorem weight_nonneg (x : ℝ) : 0≤latentWeight x := indicator_nonneg (fun _ _ => (exp_pos _).le) x
theorem weight_integrable : Integrable latentWeight := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact (by fun_prop : Continuous (fun z : ℝ => exp (-(z^2/2)))).continuousOn.integrableOn_compact isCompact_Icc

theorem weight_pos : 0<massOf latentWeight := by
  rw [massOf,integral_pos_iff_support_of_nonneg weight_nonneg weight_integrable]
  have support : Function.support latentWeight = trunc := by
    ext z;by_cases h:z∈trunc <;> simp [latentWeight,Function.mem_support,h]
  rw [support,trunc,Real.volume_Icc];norm_num

instance : IsProbabilityMeasure latent := normalized_probability weight_meas weight_nonneg weight_pos
instance : NullSingletonClass latent := by dsimp [latent,densityMeasure]; infer_instance

theorem latent_support : ∀ᵐz ∂latent,z∈trunc := by
  unfold latent densityMeasure
  apply (ae_withDensity_iff (f:=fun x => ((normalizedDensity latentWeight x).toNNReal:ℝ≥0∞)) ((weight_meas.div_const _).real_toNNReal.coe_nnreal_ennreal)).mpr
  filter_upwards with x hx
  by_contra h;simp [normalizedDensity,latentWeight,h] at hx

theorem latent_lp : MemLp id 2 latent := MemLp.of_bound measurable_id.aestronglyMeasurable 1
  (latent_support.mono fun z hz => by simpa [Real.norm_eq_abs] using (abs_le.mpr hz : |z|≤1))

def latentVariance := variance id latent
theorem latentVariance_pos : 0<latentVariance := by
  apply lt_of_le_of_ne (variance_nonneg ..)
  intro h
  have ae := ae_eq_integral_of_variance_eq_zero latent_lp h.symm
  have ne := latent.ae_ne (∫z,id z ∂latent)
  obtain ⟨z,hz,hn⟩ := (ae.and ne).exists
  exact hn hz

theorem latentVariance_le : latentVariance≤1 := by
  rw [latentVariance,variance_eq_sub latent_lp]
  have b : (∫z,(id z)^2 ∂latent)≤1 := by
    calc
      _ ≤ ∫ _ : ℝ,(1:ℝ) ∂latent := by
        apply integral_mono_ae latent_lp.integrable_sq (integrable_const _)
        filter_upwards [latent_support] with z hz
        dsimp;have H := sq_le_sq₀ (abs_nonneg z) (by norm_num : (0:ℝ)≤1) |>.mpr (abs_le.mpr hz)
        simpa using H
      _=1 := by simp
  change (∫z,(id z)^2 ∂latent)-(∫z,id z ∂latent)^2≤1
  linarith [sq_nonneg (∫z,id z ∂latent)]

def slope (m j : ℕ) := j*amp m
theorem amp_sq {m : ℕ} (hm : 0<m) : (m:ℝ)*(amp m)^2=1/256 := by
  unfold amp;field_simp; nlinarith [Real.sq_sqrt (show 0≤(m:ℝ) by positivity)]

theorem energy_approx {m j : ℕ} (hm : 0<m) (hj : j≤m) {z : ℝ} (hz : z∈trunc) :
    |energy m j z-slope m j*z|≤1 := by
  have hp := amp_pos hm
  have c : |amp m*z|≤amp m := by
    rw [abs_mul,abs_of_pos hp];simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hz : |z|≤1) hp.le
  have L := log_approx (x:=amp m*z) (c.trans (by linarith [amp_le hm]))
  have Q := (sq_le_sq₀ (abs_nonneg _) hp.le).mpr c
  rw [sq_abs] at Q
  have J := mul_le_mul_of_nonneg_left L (show (0:ℝ)≤j by positivity)
  have hsq := (sq_le_sq₀ (abs_nonneg z) (by norm_num : (0:ℝ)≤1)).mpr (abs_le.mpr hz)
  rw [sq_abs] at hsq
  have M := mul_le_mul_of_nonneg_right (show (j:ℝ)≤m by exact_mod_cast hj) (sq_nonneg (amp m))
  have Q' := mul_le_mul_of_nonneg_left Q (show (0:ℝ)≤j by positivity)
  rw [amp_sq hm] at M
  have eq : energy m j z-slope m j*z=z^2/2+j*(log (1+amp m*z)-amp m*z) := by unfold energy stepLog slope;ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (show (0:ℝ)≤j by positivity)]
  norm_num;nlinarith

theorem energy_meas (m j : ℕ) : Measurable (energy m j) := by unfold energy stepLog;fun_prop
theorem slope_nonneg {m : ℕ} (hm : 0<m) (j) : 0≤slope m j := mul_nonneg (Nat.cast_nonneg _) (amp_pos hm).le

theorem energy_bound {m j : ℕ} (hm : 0<m) (hj : j≤m) {z : ℝ} (hz : z∈trunc) : |energy m j z|≤1+slope m j := by
  have h := abs_sub_le (energy m j z) (slope m j*z) 0
  simp only [sub_zero,abs_mul,abs_of_nonneg (slope_nonneg hm j)] at h
  have H := mul_le_mul_of_nonneg_left (abs_le.mpr hz : |z|≤1) (slope_nonneg hm j)
  linarith [energy_approx hm hj hz]

theorem energy_lp {m j : ℕ} (hm : 0<m) (hj : j≤m) : MemLp (energy m j) 2 latent :=
  MemLp.of_bound (energy_meas ..).aestronglyMeasurable _ (latent_support.mono fun z hz => energy_bound hm hj hz)

end ProcessInformation
