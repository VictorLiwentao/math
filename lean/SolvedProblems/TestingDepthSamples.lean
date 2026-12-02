module

public import SolvedProblems.TestingDepthGaussian
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
namespace TukeyTesting
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
def ratio (p : Bits) (z : Plane) := densityFactor p z/normalizer base p
theorem norm_pos (p : Bits) : 0<normalizer base p := zero_lt_one.trans_le (normalizer_bounds base p).1
theorem ratio_bounds (p : Bits) (z : Plane) : 0<ratio p z ∧ ratio p z≤4 := by
  refine ⟨div_pos (zero_lt_one.trans_le (factor_bounds ..).1) (norm_pos p),(div_le_iff₀ (norm_pos p)).2 ?_⟩
  linarith [(factor_bounds p z).2,(normalizer_bounds base p).1]
theorem ratio_z (p : Bits) : Continuous (ratio p) := (factor_cont_z p).div_const _
theorem ratio_p (z : Plane) : Continuous (fun p => ratio p z) :=
  (factor_cont_p z).div (normalizer_cont base) (fun p => (norm_pos p).ne')
theorem ratio_int (p : Bits) : Integrable (ratio p) base := (factor_integrable base p).div_const _
def law (p : Bits) := base.withDensity fun z => ENNReal.ofReal (ratio p z)
theorem law_apply (p : Bits) {S : Set Plane} (hs : MeasurableSet S) :
    law p S=ENNReal.ofReal (∫ z in S,ratio p z ∂base) := by
  rw [law,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal (ratio_int p).restrict
    (ae_of_all _ fun z => (ratio_bounds p z).1.le)]
instance (p : Bits) : IsProbabilityMeasure (law p) where
  measure_univ := by
    rw [law_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold ratio; rw [integral_div,show (∫ z,densityFactor p z ∂base)=normalizer base p from rfl,div_self (norm_pos p).ne']; simp
theorem law_half (p : Bits) (u : Direction) (s : ℝ) :
    (law p).real (half u s) = (∫ z in half u s,densityFactor p z ∂base)/normalizer base p := by
  rw [measureReal_def,law_apply p (measurable_half ..),ENNReal.toReal_ofReal (integral_nonneg (fun z => (ratio_bounds p z).1.le))]
  exact integral_div _ _

abbrev Sample (n : ℕ) := Fin n → Plane
def iid (μ : Measure Plane) (n : ℕ) : Measure (Sample n) := Measure.pi (fun _ => μ)
def productRatio (n : ℕ) (p : Bits) (x : Sample n) := ∏ i,ratio p (x i)
theorem product_pos (n : ℕ) (p : Bits) (x : Sample n) : 0<productRatio n p x :=
  Finset.prod_pos (fun i _ => (ratio_bounds p (x i)).1)
theorem product_bound (n : ℕ) (p : Bits) (x : Sample n) : productRatio n p x≤4^n := by
  calc productRatio n p x ≤ ∏ _ : Fin n,(4:ℝ) := by
         unfold productRatio
         exact Finset.prod_le_prod₀ (fun i _ => (ratio_bounds p (x i)).1.le) (fun i _ => (ratio_bounds p (x i)).2)
       _ = _ := by simp
theorem product_z (n : ℕ) (p : Bits) : Continuous (productRatio n p) :=
  continuous_finsetProd _ fun i _ => (ratio_z p).comp (continuous_apply i)
theorem product_p (n : ℕ) (x : Sample n) : Continuous (fun p => productRatio n p x) :=
  continuous_finsetProd _ fun i _ => ratio_p (x i)
instance (n : ℕ) : IsProbabilityMeasure (iid base n) := by unfold iid; infer_instance
theorem product_int (n : ℕ) (p : Bits) : Integrable (productRatio n p) (iid base n) :=
  (integrable_const (4^n:ℝ)).mono' (product_z n p).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (product_pos ..)]; exact product_bound ..)

theorem iid_density (n : ℕ) (p : Bits) :
    iid (law p) n = (iid base n).withDensity fun x => ENNReal.ofReal (productRatio n p x) := by
  apply Measure.pi_eq
  intro S hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),←ofReal_integral_eq_lintegral_ofReal (product_int n p).restrict
    (ae_of_all _ (fun x => (product_pos n p x).le))]
  unfold iid productRatio
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod]
  simp_rw [law_apply p (hs _)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun z => (ratio_bounds p z).1.le))

def acceptance {n : ℕ} (μ : Measure Plane) (test : Sample n→ℝ) := ∫ x,test x ∂iid μ n
theorem acceptance_cont {n : ℕ} (test : Sample n→ℝ) (ht : Measurable test)
    (bounded : ∀ x,0≤test x ∧ test x≤1) : Continuous (fun p => acceptance (law p) test) := by
  have eq (p : Bits) : acceptance (law p) test = ∫ x,productRatio n p x*test x ∂iid base n := by
    unfold acceptance; rw [iid_density,integral_withDensity_eq_integral_toReal_smul
      (product_z n p).measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) test]
    simp only [ENNReal.toReal_ofReal (product_pos ..).le,smul_eq_mul]
  simp_rw [eq]
  apply continuous_of_dominated (bound:=fun _ => (4^n:ℝ))
    (fun p => ((product_z n p).measurable.mul ht).aestronglyMeasurable) _ (integrable_const _)
    (ae_of_all _ fun x => (product_p n x).mul continuous_const)
  intro p; apply ae_of_all; intro x
  change ‖productRatio n p x*test x‖ ≤ 4^n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (product_pos ..).le (bounded x).1)]
  exact (mul_le_of_le_one_right (product_pos ..).le (bounded x).2).trans (product_bound ..)

end TukeyTesting
