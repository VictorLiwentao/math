module

public import SolvedProblems.DistanceEnergyMagnitude
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Finset Matrix Real Set Filter Topology
open scoped RealInnerProductSpace MatrixOrder
abbrev Frequency (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite signed tests for conditional negative definiteness of the distance. -/
def distanceNegative (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (n : ℕ) (p : Fin n → X) (a : Fin n → ℝ), (∑ i, a i) = 0 →
    ∑ i, ∑ j, a i * a j * dist (p i) (p j) ≤ 0

theorem exp_distance_positive {X : Type*} [PseudoMetricSpace X]
    (o : X) (negD : distanceNegative X) {n : ℕ} (p : Fin n → X) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * exp (-dist (p i) (p j)) := by
  classical
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dist (p i) o + dist (p j) o - dist (p i) (p j)
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply,star_trivial]
      rw [dist_comm (p j) (p i), add_comm (dist (p j) o)]
    · intro w
      rw [star_trivial, ← FirstMagnitude.energy_quad]
      let W := ∑ i, w i
      have h := negD (n+1) (Fin.cases o p) (Fin.cases (-W) w) (by simp [Fin.sum_univ_succ,W])
      simp only [Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,dist_self,mul_zero,
        zero_add,Finset.sum_add_distrib] at h
      change 0 ≤ ∑ i, ∑ j, w i*w j*(dist (p i) o + dist (p j) o - dist (p i) (p j))
      have A : (∑ i,∑ j,w i*w j*dist (p i) o) = ∑ i,w i*W*dist (p i) o := by
        apply sum_congr rfl; intro i _
        simp [W,Finset.mul_sum,Finset.sum_mul]
      have B : (∑ i,∑ j,w i*w j*dist (p j) o) = ∑ j,W*w j*dist o (p j) := by
        rw [sum_comm]
        apply sum_congr rfl; intro j _
        simp [W,Finset.sum_mul,dist_comm o]
      simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,A,B]
      simp only [neg_mul,mul_neg,sum_neg_distrib] at h
      linarith
  let b (i : Fin n) := a i * exp (-dist (p i) o)
  have q := (FirstMagnitude.schur_exponential H hH).dotProduct_mulVec_nonneg b
  rw [star_trivial,←FirstMagnitude.energy_quad] at q
  change 0 ≤ ∑ i, ∑ j, b i*b j*(exp (H i j)-1) at q
  have exact_exp (i j : Fin n) :
      b i*b j*exp (H i j) = a i*a j*exp (-dist (p i) (p j)) := by
    dsimp [b,H]
    calc
      _ = (a i*a j)*(exp (-dist (p i) o)*exp (-dist (p j) o)*
            exp (dist (p i) o+dist (p j) o-dist (p i) (p j))) := by ring
      _ = _ := by rw [←exp_add,←exp_add]; congr 2; ring
  simp_rw [mul_sub,mul_one,exact_exp,Finset.sum_sub_distrib] at q
  have constant := FirstMagnitude.energy_constant 1 b
  simp only [FirstMagnitude.energy,mul_one,one_mul] at constant
  rw [constant] at q
  linarith [sq_nonneg (∑ i,b i)]

theorem cos_test_positive {d : ℕ} (f : Frequency d → ℝ)
    (h : ∀ (n : ℕ) (p : Fin n → Frequency d) (a : Fin n → ℝ),
      0 ≤ ∑ i,∑ j,a i*a j*f (p i-p j))
    {n : ℕ} (p : Fin n → Frequency d) (a : Fin n → ℝ) (z : Frequency d) :
    0 ≤ ∑ i, ∑ j, a i*a j*(f (p i-p j)*cos (2*π*inner ℝ (p i-p j) z)) := by
  have hc := h n p (fun i => a i*cos (2*π*inner ℝ (p i) z))
  have hs := h n p (fun i => a i*sin (2*π*inner ℝ (p i) z))
  convert add_nonneg hc hs using 1
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [inner_sub_left,mul_sub,cos_sub]
  ring

end BanachMagnitude
