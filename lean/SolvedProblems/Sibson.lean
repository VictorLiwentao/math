module

public import SolvedProblems.SibsonComparison
public import SolvedProblems.SibsonInfinity
public import SolvedProblems.SibsonOne

/-!
# Sibson comparison at every positive order

For a signal law μ and a location map U we use the density g(‖z - U(x)‖)
relative to output volume. For a normalized noise profile this is the
additive-noise channel, indexed by the original input. All integrals
allow infinite information. Normalization is unnecessary for the inequalities.
-/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure X) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {U V : X → E} {a : ℝ≥0∞}

/-- The positive-order Sibson information. The value at zero is unused. -/
def sibson (μ : Measure X) (U : X → E) (g : ℝ → ℝ) (a : ℝ≥0∞) : EReal :=
  if a = ∞ then infinity μ U g
  else if a = 1 then (mutualInfo μ U g : EReal)
  else information μ U g a.toReal

theorem sibson_le (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) (ha : 0 < a) :
    sibson μ V g a ≤ sibson μ U g a := by
  unfold sibson
  split_ifs with htop hone
  · exact infinity_le μ hU hV h hg
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (mutual_le μ hU hV h hg)
  · exact information_le μ hU hV h hg (ENNReal.toReal_pos ha.ne' htop)
      ((ENNReal.toReal_eq_one_iff a).not.mpr hone)

/-- Theorem C for arbitrary planar input laws. -/
theorem planar_sibson (μ : Measure ℂ) [IsProbabilityMeasure μ] {T : ℂ → ℂ}
    (hT : LipschitzWith 1 T) (hg : IsRadialProfile g ℂ) (ha : 0 < a) :
    sibson μ T g a ≤ sibson μ id g a :=
  sibson_le μ measurable_id hT.continuous.measurable (planar μ hT) hg ha

/-- Theorem C for finite labels with a lifted motion. -/
theorem finite_sibson [Fintype X] [DecidableEq X] [MeasurableSingletonClass X]
    (motion : AnalyticMotion Finset.univ (embed ∘ U) (embed ∘ V))
    (hg : IsRadialProfile g E) (ha : 0 < a) :
    sibson μ V g a ≤ sibson μ U g a :=
  sibson_le μ (measurable_of_finite U) (measurable_of_finite V) (finite μ motion) hg ha

/-- Supremum over input laws, including laws assigning zero mass to some labels. -/
def capacity (U : X → E) (g : ℝ → ℝ) (a : ℝ≥0∞) : EReal :=
  ⨆ μ : {μ : Measure X // IsProbabilityMeasure μ}, sibson μ.val U g a

theorem finite_capacity [Fintype X] [DecidableEq X] [MeasurableSingletonClass X]
    (motion : AnalyticMotion Finset.univ (embed ∘ U) (embed ∘ V))
    (hg : IsRadialProfile g E) (ha : 0 < a) :
    capacity V g a ≤ capacity U g a := by
  apply iSup_mono
  intro ν
  let : IsProbabilityMeasure ν.val := ν.property
  exact finite_sibson ν.val motion hg ha

/-- The fixed-prior comparison passes to right limits at zero when they exist. -/
theorem order_zero (hU : Measurable U) (hV : Measurable V)
    (h : Comparison μ U V) (hg : IsRadialProfile g E) {u v : EReal}
    (hu : Tendsto (sibson μ U g) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (sibson μ V g) (𝓝[>] 0) (𝓝 v)) : v ≤ u := by
  apply le_of_tendsto_of_tendsto hv hu
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sibson_le μ hU hV h hg hx

end RadialMixture.Sibson
