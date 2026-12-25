module

public import Kalton.Assemble

/-! # Kalton's embedding questions

An actual target metric space, a bijection with both Lipschitz bounds,
an explicit pair of coarse controls, and uniform embeddings of the
whole space and the closed unit ball.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

universe u

/-- Stability for all ultrafilters, including principal ones. -/
def Stable (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (x y : ℕ → Y), Bornology.IsBounded (Set.range x) → Bornology.IsBounded (Set.range y) →
    ∀ U V : Ultrafilter ℕ,
    limUnder U.toFilter (fun i => limUnder V.toFilter (fun j => dist (x i) (y j))) =
    limUnder V.toFilter (fun j => limUnder U.toFilter (fun i => dist (x i) (y j)))

def Coarse {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ ρ ω : ℝ → ℝ, Monotone ρ ∧ Monotone ω ∧ Tendsto ρ atTop atTop ∧
    ∀ x y, ρ (dist x y) ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ ω (dist x y)

structure Copy (E : Type*) where
  val : E

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Build
variable [SeparableSpace E] [SeparableSpace (Dual E)]

instance copyMetric : MetricSpace (Copy E) where
  dist x y := distance x.val y.val
  dist_self x := le_antisymm (by simpa using dist_middle.hi x.val x.val)
    (by simpa using dist_middle.lo x.val x.val)
  dist_comm x y := dist_middle.sym x.val y.val
  dist_triangle x y z := dist_middle.tri x.val y.val z.val
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    change distance x y = 0 at h
    have he : x = y := sub_eq_zero.mp (norm_eq_zero.mp
      (by linarith [dist_middle.lo x y, norm_nonneg (x-y)]))
    rw [he]

lemma copy_bnd {x : ℕ → Copy E} (h : Bornology.IsBounded (Set.range x)) :
    Bnd (fun i => (x i).val) := by
  obtain ⟨R, hr⟩ := Metric.isBounded_range_iff.mp h
  refine ⟨3*R + ‖(x 0).val‖, fun i => ?_⟩
  have hm := (dist_middle.lo (x i).val (x 0).val).trans (hr i 0)
  linarith [norm_le_norm_add_norm_sub (x 0).val (x i).val, norm_sub_rev (x 0).val (x i).val]

lemma copy_stable (r : Reflexive E) : Stable (Copy E) := by
  intro x y hx hy U V
  refine (dist_stable r (copy_bnd hx) (copy_bnd hy) U V).trans ?_
  exact congrArg (ul V) (funext fun j =>
    congrArg (ul U) (funext fun i => dist_comm (y j) (x i)))

lemma copy_le (x y : E) : dist (Copy.mk x) (Copy.mk y) ≤ dist x y := by
  rw [dist_eq_norm]
  exact dist_middle.hi x y

lemma copy_ge (x y : E) : dist x y / 3 ≤ dist (Copy.mk x) (Copy.mk y) := by
  rw [dist_eq_norm]
  exact dist_middle.lo x y

end Build

/-- The embedding in Theorem A. The target has the same underlying cardinality.
The only algebraic assumption beyond the real normed space structure is
surjectivity of the canonical embedding into the bidual. -/
theorem separable_reflexive [SeparableSpace E]
    (r : Function.Surjective (inclusionInDoubleDual ℝ E)) :
    ∃ (Y : Type u) (_inst : MetricSpace Y) (e : E ≃ Y), Stable Y ∧
      (∀ x y, dist x y / 3 ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ dist x y) ∧
      LipschitzWith 1 e ∧ AntilipschitzWith 3 e ∧ Coarse e ∧
      IsUniformEmbedding e ∧
      IsUniformEmbedding (fun x : Metric.closedBall (0 : E) 1 => e x.val) := by
  let : SeparableSpace (Dual E) := Reflexive.separable (E := E) r
  let e : E ≃ Copy E := ⟨Copy.mk, Copy.val, fun _ => rfl, fun _ => rfl⟩
  have hl : LipschitzWith 1 e := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact copy_le x y
  have ha : AntilipschitzWith 3 e := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    norm_num
    change dist x y ≤ 3 * dist (Copy.mk x) (Copy.mk y)
    linarith [copy_ge x y]
  have hu := ha.isUniformEmbedding hl.uniformContinuous
  refine ⟨Copy E, copyMetric, e, copy_stable r, fun x y => ⟨copy_ge x y, copy_le x y⟩, hl, ha,
    ?_, hu, hu.comp isometry_subtype_coe.isUniformEmbedding⟩
  refine ⟨fun t => t/3, id, fun _ _ h => by dsimp; linarith, monotone_id, ?_,
    fun x y => ⟨copy_ge x y, copy_le x y⟩⟩
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (3*t)] with x hx
  linarith

end Kalton
