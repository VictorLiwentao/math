module

public import SolvedProblems.SummableRestrictions

@[expose] public section

namespace SummableRestrictions
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
open Classical

def weightMeasure (w : ℕ → ℝ≥0) : Measure ℕ :=
  Measure.sum fun n => (w n : ℝ≥0∞) • Measure.dirac n

def weight (w : ℕ → ℝ≥0) (S : Set ℕ) : ℝ≥0∞ :=
  ∑' n, if n ∈ S then (w n : ℝ≥0∞) else 0

theorem weight_apply (w : ℕ → ℝ≥0) (S : Set ℕ) : weightMeasure w S = weight w S := by
  rw [weightMeasure,Measure.sum_apply _ MeasurableSet.of_discrete,weight]
  apply tsum_congr
  intro n
  simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,smul_eq_mul]
  by_cases hn : n ∈ S <;> simp [hn]

theorem atom_weight (w : ℕ → ℝ≥0) (n : ℕ) : weightMeasure w {n} = w n := by
  rw [weight_apply,weight]
  simp

/-- No tall summable ideal is Katětov-homogeneous. The weights need not be
given in decreasing order. The map ranges in the positive restriction. -/
theorem tall_summable (w : ℕ → ℝ≥0) (inf : (∑' n, (w n : ℝ≥0∞)) = ⊤)
    (tall : Tendsto w atTop (𝓝 0)) :
    ∃ A : Set ℕ, weight w A = ⊤ ∧ ¬ ∃ f : ℕ → ℕ, (∀ n, f n ∈ A) ∧
      ∀ B : Set ℕ, B ⊆ A → weight w B ≠ ⊤ → weight w (f ⁻¹' B) ≠ ⊤ := by
  have univ : weightMeasure w Set.univ = ⊤ := by simpa [weight_apply,weight] using inf
  have atoms (n : ℕ) : weightMeasure w {n} ≠ ⊤ := by rw [atom_weight]; exact ENNReal.coe_ne_top
  have tn : Tendsto (fun n => weightMeasure w {n}) atTop (𝓝 0) := by
    simp_rw [atom_weight]
    exact_mod_cast ENNReal.continuous_coe.continuousAt.tendsto.comp tall
  simpa only [weight_apply] using nonhomogeneous (weightMeasure w) univ atoms tn

end
end SummableRestrictions
