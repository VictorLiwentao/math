module

public import Kalton.Embedding
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-! # Restricting scalars

We include the complex case by transporting an arbitrary real bidual
functional across the real-linear identification of the two duals.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

lemma reflexive_real [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (r : Function.Surjective (inclusionInDoubleDual 𝕜 E)) : Reflexive E := by
  intro G
  let J : Dual E ≃L[ℝ] StrongDual 𝕜 E := StrongDual.extendRCLikeL
  let H : Dual (StrongDual 𝕜 E) := G.comp J.symm.toContinuousLinearMap
  obtain ⟨x, hx⟩ := r (StrongDual.extendRCLike H)
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  calc
    _ = RCLike.re (J f x) := (StrongDual.re_extendRCLike_apply (𝕜 := 𝕜) f x).symm
    _ = RCLike.re (inclusionInDoubleDual 𝕜 E x (J f)) := rfl
    _ = H (J f) := by rw [hx, StrongDual.re_extendRCLike_apply]
    _ = G f := by
      change G (J.symm (J f)) = G f
      rw [J.symm_apply_apply]

/-- Theorem A, with scalars either real or complex. -/
theorem embedding [SeparableSpace E]
    (r : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    ∃ (Y : Type u) (_inst : MetricSpace Y) (e : E ≃ Y), Stable Y ∧
      (∀ x y, dist x y / 3 ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ dist x y) ∧
      LipschitzWith 1 e ∧ AntilipschitzWith 3 e ∧ Coarse e ∧
      IsUniformEmbedding e ∧
      IsUniformEmbedding (fun x : Metric.closedBall (0 : E) 1 => e x.val) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  exact separable_reflexive (E := E) (reflexive_real r)

end Kalton

