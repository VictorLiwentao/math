import DMM.Mixed

/-! Inhomogeneous projective coordinates and the Hermitian Fubini--Study
matrix. A universal normalization can be absorbed into the test. -/
noncomputable section
namespace DMM
open Function Filter Topology

def affineImage (i : Fin 4) (p : Point ℂ) : Ambient :=
  fun j => vector p (i.succAbove j) / vector p i

lemma scaled_index (c : ℂ) (p : Point ℂ) (i : Fin 4) :
    vector (scaled c p) i = c * vector p i := by
  fin_cases i <;> rfl

lemma affineImage_scale (i : Fin 4) (c : ℂ) (hc : c ≠ 0) (p : Point ℂ) :
    affineImage i (scaled c p) = affineImage i p := by
  funext j
  unfold affineImage
  rw [scaled_index,scaled_index,mul_div_mul_left _ _ hc]

def bracket (v w : Ambient) : ℂ := ∑ j, v j * star (w j)

def fsCoeff (z : Ambient) : MetricCoeffs :=
  fun v w =>
    ((1 + bracket z z) * bracket v w - bracket v z * bracket z w) /
      (1 + bracket z z)^2

lemma bracket_left (c : ℂ) (v w : Ambient) :
    bracket (c • v) w = c * bracket v w := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma bracket_right (c : ℂ) (v w : Ambient) :
    bracket v (c • w) = star c * bracket v w := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fs_weight (z : Ambient) : weightLaw (fsCoeff z) := by
  intro a b v
  unfold fsCoeff
  rw [bracket_left,bracket_right,bracket_left,bracket_right]
  ring

end DMM
