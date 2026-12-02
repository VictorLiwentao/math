module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace MetricDepthCells
open Set MeasureTheory Classical
open scoped ENNReal unitInterval
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev cell (a b : X) := {x | dist x a ≤ dist x b}
abbrev strictCell (a b : X) := {x | dist x a < dist x b}

theorem closed_cell (a b : X) : IsClosed (cell a b) :=
  isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Every point of every constant-speed minimizing segment with endpoints in the set belongs
to the set. This permits spaces with more than one minimizing geodesic. -/
def GeodesicallyConvex (S : Set X) : Prop :=
  ∀ γ : I → X, (∀ s t, dist (γ s) (γ t) = |(s:ℝ)-(t:ℝ)| * dist (γ 0) (γ 1)) →
    γ 0 ∈ S → γ 1 ∈ S → ∀ t, γ t ∈ S

def depth (μ : Measure X) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ a b, x ∈ cell a b ∧ r = μ.real (cell a b)}

def region (μ : Measure X) (α : ℝ) := {x | α ≤ depth μ x}

theorem in_region (μ : Measure X) (α : ℝ) (x : X) :
    x ∈ region μ α ↔ ∀ a b, x ∈ cell a b → α ≤ μ.real (cell a b) := by
  unfold region depth
  change α ≤ sInf {r : ℝ | ∃ a b, x ∈ cell a b ∧ r = μ.real (cell a b)} ↔ _
  have lb : BddBelow {r : ℝ | ∃ a b, x ∈ cell a b ∧ r = μ.real (cell a b)} :=
    ⟨0,by rintro r ⟨_,_,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
  constructor
  · exact fun h a b hx => h.trans (csInf_le lb ⟨a,b,hx,rfl⟩)
  · intro h
    apply le_csInf (s := {r : ℝ | ∃ a b, x ∈ cell a b ∧ r = μ.real (cell a b)})
      ⟨μ.real (cell x x),x,x,(show dist x x ≤ dist x x from le_rfl),rfl⟩
    rintro r ⟨a,b,hx,rfl⟩
    exact h a b hx

def twoPoint (u v : X) : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac u + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v

theorem twoPoint_mass (u v : X) {S : Set X} (hs : MeasurableSet S) :
    (twoPoint u v).real S = (if u ∈ S then 1/2 else 0) + (if v ∈ S then 1/2 else 0) := by
  classical
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [measureReal_def,twoPoint,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hs,
      hu,hv,ENNReal.toReal_add,div_eq_mul_inv] <;> norm_num

instance twoPointProbability (u v : X) : IsProbabilityMeasure (twoPoint u v) where
  measure_univ := by
    simp [twoPoint,Measure.add_apply,Measure.smul_apply,← two_mul, ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)]

theorem ends_in_region (u v : X) : u ∈ region (twoPoint u v) (1/2) ∧
    v ∈ region (twoPoint u v) (1/2) := by
  constructor <;> apply (in_region ..).mpr <;> intro a b h <;>
    rw [twoPoint_mass _ _ (closed_cell a b).measurableSet] <;>
    split_ifs <;> first | norm_num | contradiction

/-- The strict comparison cells are exactly the complements of the closed cells formed
with the two sites exchanged. -/
theorem region_convex_of_cells (convex : ∀ a b : X, GeodesicallyConvex (strictCell a b))
    (μ : Measure X) (α : ℝ) : GeodesicallyConvex (region μ α) := by
  intro γ hg h0 h1 t
  apply (in_region ..).mpr
  intro a b hc
  by_contra! low
  have e0 := (in_region ..).mp h0 a b
  have e1 := (in_region ..).mp h1 a b
  have z0 : dist (γ 0) b < dist (γ 0) a := lt_of_not_ge (fun h => low.not_ge (e0 h))
  have z1 : dist (γ 1) b < dist (γ 1) a := lt_of_not_ge (fun h => low.not_ge (e1 h))
  have ex : dist (γ t) b < dist (γ t) a := convex b a γ hg z0 z1 t
  exact ex.not_ge hc

theorem cells_of_twoPoint (h : ∀ u v : X, GeodesicallyConvex (region (twoPoint u v) (1/2))) :
    ∀ a b : X, GeodesicallyConvex (strictCell a b) := by
  intro a b γ hg h0 h1 t
  have ends := ends_in_region (γ 0) (γ 1)
  have mid := h _ _ γ hg ends.1 ends.2 t
  change dist (γ t) a < dist (γ t) b
  by_contra! bad
  have hb : γ t ∈ cell b a := bad
  have z := (in_region ..).mp mid b a hb
  have e0 : γ 0 ∉ cell b a := not_le_of_gt (show dist (γ 0) a < dist (γ 0) b from h0)
  have e1 : γ 1 ∉ cell b a := not_le_of_gt (show dist (γ 1) a < dist (γ 1) b from h1)
  rw [twoPoint_mass _ _ (closed_cell b a).measurableSet] at z
  norm_num [e0,e1] at z

/-- In every geodesic metric space, universal convexity of comparison-depth regions,
the equal two-atom test at half depth, and convexity of every strict comparison cell are
equivalent. The proof also works without assuming the existence of a segment for each pair. -/
theorem cell_characterization :
    ((∀ (μ : Measure X) [IsProbabilityMeasure μ] (α : ℝ), GeodesicallyConvex (region μ α)) ↔
      ∀ u v : X, GeodesicallyConvex (region (twoPoint u v) (1/2))) ∧
    ((∀ u v : X, GeodesicallyConvex (region (twoPoint u v) (1/2))) ↔
      ∀ a b : X, GeodesicallyConvex (strictCell a b)) := by
  exact ⟨⟨fun h u v => h _ _,fun h μ _ α => region_convex_of_cells (cells_of_twoPoint h) μ α⟩,
    ⟨cells_of_twoPoint,fun h u v => region_convex_of_cells h _ _⟩⟩


section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

theorem euclidean_convex_cells (a b : E) : GeodesicallyConvex (strictCell a b) := by
  let L := innerSL ℝ (b-a)
  have e : strictCell a b = {x | L x < (‖b‖^2 - ‖a‖^2)/2} := by
    ext x
    change dist x a < dist x b ↔ _
    rw [dist_eq_norm,dist_eq_norm]
    have ha := norm_sub_sq_real x a
    have hb := norm_sub_sq_real x b
    have form : L x = ⟪x,b⟫_ℝ - ⟪x,a⟫_ℝ := by
      simp only [L,innerSL_apply_apply,inner_sub_left,real_inner_comm b x,real_inner_comm a x]
    change _ ↔ L x < _
    rw [form]
    constructor
    · intro h
      have hh := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
      linarith
    · intro h
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith
  have cv : Convex ℝ (strictCell a b) := e ▸ convex_halfSpace_lt L.toLinearMap.isLinear _
  intro γ hg h0 h1 t
  apply cv.segment_subset h0 h1
  apply mem_segment_iff_wbtw.mpr
  apply dist_add_dist_eq_iff.mp
  rw [hg 0 t,hg t 1]
  change |(0:ℝ)-t.val| * dist (γ 0) (γ 1) + |t.val-1| * dist (γ 0) (γ 1) = _
  simp only [zero_sub,abs_neg,abs_of_nonneg t.2.1,
    abs_of_nonpos (sub_nonpos.mpr t.2.2)]
  ring

theorem euclidean_regions [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (α : ℝ) :
    GeodesicallyConvex (region μ α) := region_convex_of_cells euclidean_convex_cells μ α

end Euclidean
end MetricDepthCells
