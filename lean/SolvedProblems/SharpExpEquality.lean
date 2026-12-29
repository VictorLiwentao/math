module

public import SolvedProblems.SharpExpMoments

/-! Equality in the exponential profile on an entire radius of the Euclidean ball. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Cubical
open MeasureTheory Real
open scoped RealInnerProductSpace

variable {d : ℕ}

def euclidean (x : Space d) := profile x.ofLp

theorem transfer (g : (Fin d → ℝ) → ℝ) (h : Integrable g) :
    Integrable (fun x : Space d => g x.ofLp) ∧
    (∫ x : Space d, g x.ofLp) = ∫ y, g y := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  exact ⟨(he.integrable_comp h.aestronglyMeasurable).mpr h,
    he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding _⟩

theorem profile_concave (x y : Fin d → ℝ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    (profile x)^a * (profile y)^b ≤ profile (a • x + b • y) := by
  have F := factor_pos d
  have X : 0<weight x := exp_pos _
  have Y : 0<weight y := exp_pos _
  have H := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le] at H
  have V := mul_le_mul_of_nonneg_left H (div_pos (gamma_level d).1 radius_pos).le
  unfold profile
  rw [Real.mul_rpow F.le X.le,Real.mul_rpow F.le Y.le,mul_mul_mul_comm,← Real.rpow_add F,
    hab,Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ F.le
  unfold weight
  rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add,Real.exp_le_exp]
  simp only [div_eq_mul_inv] at V ⊢
  linarith only [V]

theorem exponential_isotropic (d : ℕ) : IsotropicDensity d euclidean := by
  obtain ⟨h,e⟩ := profile_mass d
  obtain ⟨hi,he⟩ := transfer _ h
  have c : Continuous (euclidean (d:=d)) := by
    unfold euclidean profile weight
    fun_prop
  have second (u : Space d) :
      Integrable (fun x => ⟪u,x⟫^2*euclidean x) ∧ (∫ x,⟪u,x⟫^2*euclidean x)=‖u‖^2 := by
    obtain ⟨a,b⟩ := profile_second u
    have v := transfer _ a
    simp_rw [direction_eq,b] at v
    exact v
  refine ⟨fun x => (mul_pos (factor_pos d) (exp_pos _)).le,c.measurable,c.upperSemicontinuous,
    ?_,?_,hi,he.trans e,fun u => (second u).1,fun u => (second u).2⟩
  · intro x
    simp [euclidean,profile,weight]
  · intro x y a b ha hb hab
    exact profile_concave x.ofLp y.ofLp ha hb hab

theorem exponential_axis {r : ℝ} (hr : 0≤r) (i : Fin d) :
    euclidean (EuclideanSpace.single i r) / euclidean (0 : Space d) =
      exp (-(level d*r/√3)) := by
  simp [euclidean,profile,weight,EuclideanSpace.single,Pi.norm_single,Real.norm_of_nonneg hr,
    radius,mul_div_cancel_left₀ _ (factor_pos _).ne']

/-- One density and one unit vector attain all the relative bounds in Theorem A. -/
theorem exponential_equality (n : ℕ) :
    ∃ (f : Space (n+1) → ℝ) (u : Space (n+1)), IsotropicDensity (n+1) f ∧ ‖u‖ = 1 ∧
      ∀ r : ℝ, 0 ≤ r → f (r • u) / f 0 = exp (-(level (n+1)*r/√3)) := by
  refine ⟨euclidean,EuclideanSpace.single 0 1,exponential_isotropic _,?_,?_⟩
  · simp [EuclideanSpace.single]
  · intro r hr
    have h : r • (EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) = EuclideanSpace.single 0 r := by
      ext j
      by_cases h : j = 0 <;> simp [EuclideanSpace.single,h]
    rw [h]
    exact exponential_axis hr _

end IsotropicRadius.Cubical
