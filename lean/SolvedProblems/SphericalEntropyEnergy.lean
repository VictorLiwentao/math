module

public import SolvedProblems.SphericalEntropyFeatures

@[expose] public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalEntropy

theorem kernel_symm {s} (α : ℝ) (x y : Sphere s) : kernel α x y = kernel α y x := by
  simp only [kernel,real_inner_comm x.val y.val]

theorem surface_apply {s} (f : Observable s) : surfaceTest s f = ∫ y, f y ∂surface s := rfl

theorem uniform_pair {s N} (α : ℝ) (X : Fin (N+1) → Sphere s) (x : Sphere s) :
    surfaceTest s (slice (empirical X) (kernelMap α)) = partition α x := by
  rw [surface_apply]
  change (∫ z : Sphere s, empirical X ((kernelMap α).curry z) ∂surface s) = _
  simp_rw [empirical_apply]
  change (∫ z, mean (fun i => kernel α z (X i)) ∂surface s) = _
  simp_rw [show ∀ z i, kernel α z (X i) = kernel α (X i) z from fun z i => kernel_symm ..]
  unfold mean
  rw [integral_const_mul,integral_finsetSum]
  · have h (i) : (∫ z, kernel α (X i) z ∂surface s) = partition α x := partition_invariant .. 
    simp_rw [h]
    exact mean_const _ _
  · exact fun i _ => (kernel_continuous α (X i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The squared norm of the unnormalized kernel discrepancy equals its
partition function times the normalized empirical pair-energy gap. -/
theorem kernel_energy {s N} (α : ℝ) (X : Fin (N+1) → Sphere s) (x : Sphere s) :
    pairTest (discrepancy X) (discrepancy X) (kernelMap α) = partition α x*energyGap α X := by
  let a := partition α x
  have hs : slice (discrepancy X) (kernelMap α) = slice (empirical X) (kernelMap α) - ContinuousMap.const _ a := by
    ext z
    change empirical X ((kernelMap α).curry z)-partition α z = _-a
    rw [partition_invariant α z x]
    rfl
  have h₁ : empirical X (ContinuousMap.const _ a) = a := by rw [empirical_apply]; exact mean_const _ _
  have h₂ : surfaceTest s (ContinuousMap.const _ a) = a := by simp [surface_apply]
  change (empirical X - surfaceTest s) (slice (discrepancy X) (kernelMap α)) = _
  rw [hs,sub_apply,(empirical X).map_sub,(surfaceTest s).map_sub,h₁,h₂,uniform_pair α X x]
  have e (z) : empirical X ((kernelMap α).curry z) = a * averageKernel α X z := by
    rw [empirical_apply]
    change mean (fun i => kernel α z (X i)) = a*(mean (fun i => kernel α z (X i)) / partition α z)
    rw [partition_invariant α z x]; dsimp [a]; field_simp [(partition_pos α x).ne']
  rw [empirical_apply]
  change (mean (fun i => empirical X ((kernelMap α).curry (X i))) - a) - (a-a) = a * (mean (fun i => averageKernel α X (X i)) - 1)
  simp_rw [e]
  simp [mean,←Finset.mul_sum]; ring

theorem energy_nonneg {s N} (X : Fin (N+1) → Sphere s) {α : ℝ} (ha : 0≤α) : 0 ≤ energyGap α X := by
  have h := energy_series (discrepancy X) α
  have hq : 0≤pairTest (discrepancy X) (discrepancy X) (kernelMap α) := h.tsum_eq ▸ tsum_nonneg (fun i => by positivity)
  rw [kernel_energy α X (X 0)] at hq
  exact nonneg_of_mul_nonneg_right hq (partition_pos _ _)

end SphericalEntropy
