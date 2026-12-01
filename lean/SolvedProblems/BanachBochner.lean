module

public import SolvedProblems.BanachSpectralPositive
public import SolvedProblems.BanachSpectralGaussian
public import SolvedProblems.BanachSpectralInversion
public import SolvedProblems.BanachCosineTransform
public import SolvedProblems.BanachNormIntegrable

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Finset Real Set Filter Topology
open scoped FourierTransform
variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The radial exponential of every finite-dimensional norm of negative type is a
characteristic function, with the Euclidean coordinates chosen by an arbitrary linear equivalence. -/
theorem spectral_probability (e : Frequency d ≃L[ℝ] X) (negD : distanceNegative X) :
    ∃ ν : Measure (Frequency d), IsProbabilityMeasure ν ∧
      ∀ z, charFun ν z = ((exp (-‖e z‖)):ℂ) := by
  let f (x : Frequency d) := exp (-‖e x‖)
  let F (x : Frequency d) := (f x : ℂ)
  have cf : Continuous f := by unfold f; fun_prop
  have ifr : Integrable f := integrable_exp_equiv_norm e
  have iF : Integrable F := ifr.ofReal
  have pd (n : ℕ) (p : Fin n → Frequency d) (a : Fin n → ℝ) :
      0 ≤ ∑ i,∑ j,a i*a j*f (p i-p j) := by
    simpa only [f,map_sub,dist_eq_norm] using exp_distance_positive 0 negD (fun i => e (p i)) a
  let P (u : Frequency d) := (𝓕 F u).re
  have cp : Continuous P := Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ iF)
  have rep (u : Frequency d) := cosine_transform_of_even f ifr cf
    (fun x => by simp [f]) u
  have dens (u : Frequency d) : P u = ∫ x, f x*cos (2*π*inner ℝ x u) := by
    change (𝓕 (fun x => (f x : ℂ)) u).re = _
    rw [rep,Complex.ofReal_re]
  apply probability_of_spectral_density F iF (by unfold F; fun_prop) (by simp [F,f]) P cp
  · intro u
    rw [dens]
    let q (x : Frequency d) := f x*cos (2*π*inner ℝ x u)
    have iq : Integrable q := by
      apply ifr.abs.mono' (by unfold q; fun_prop)
      filter_upwards with x
      simp only [q,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    apply pd_integral_nonneg q (by unfold q; fun_prop) iq
    · intro x
      simp only [q,f,abs_mul,abs_exp]
      exact mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
        (abs_nonneg _) (abs_cos_le_one _)
    · exact fun n p a => cos_test_positive f pd p a u
  · intro u
    rw [dens]
    exact rep u

end BanachMagnitude
