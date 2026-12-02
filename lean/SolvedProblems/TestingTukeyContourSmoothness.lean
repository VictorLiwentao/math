module

public import SolvedProblems.TestingDepthMass
public import SolvedProblems.TestingDepthSamples

@[expose] public section
noncomputable section
namespace TukeyTesting
open Set Filter MeasureTheory ProbabilityTheory Topology
def normalDensity (z : Plane) := gaussianPDFReal 0 1 z.1*gaussianPDFReal 0 1 z.2
theorem normalDensity_cont : Continuous normalDensity := by unfold normalDensity gaussianPDFReal; fun_prop
theorem normalDensity_pos (z : Plane) : 0<normalDensity z :=
  mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem base_density : base = volume.withDensity (fun z : Plane => ENNReal.ofReal (normalDensity z)) := by
  unfold base normal
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,prod_withDensity (by fun_prop) (by fun_prop),Measure.volume_eq_prod ℝ ℝ]
  congr 1; funext z
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)).symm

/-- An everywhere positive continuous Lebesgue density comparable above and below to the
standard planar Gaussian density, with law-dependent positive constants. -/
def gaussianTails (μ : Measure Plane) : Prop :=
  ∃ f : Plane→ℝ,Continuous f ∧ (∀ z,0<f z) ∧ μ=volume.withDensity (fun z => ENNReal.ofReal (f z)) ∧
    ∃ c C : ℝ,0<c ∧ ∀ z,c*normalDensity z≤f z ∧ f z≤C*normalDensity z

theorem law_admissible (p : Bits) : gaussianTails (law p) := by
  let f (z : Plane) := normalDensity z*ratio p z
  refine ⟨f,normalDensity_cont.mul (ratio_z p),fun z => mul_pos (normalDensity_pos _) (ratio_bounds ..).1,?_,1/4,4,by norm_num,?_⟩
  · unfold law
    rw [base_density,←withDensity_mul volume normalDensity_cont.measurable.ennreal_ofReal (ratio_z p).measurable.ennreal_ofReal]
    congr 1; funext z
    exact (ENNReal.ofReal_mul (normalDensity_pos z).le).symm
  · intro z
    have lo : 1/4≤ratio p z := (le_div_iff₀ (norm_pos p)).mpr (by linarith [(factor_bounds p z).1,(normalizer_bounds base p).2])
    dsimp [f]
    rw [mul_comm (normalDensity z)]
    exact ⟨mul_le_mul_of_nonneg_right lo (normalDensity_pos _).le,mul_le_mul_of_nonneg_right (ratio_bounds ..).2 (normalDensity_pos _).le⟩

def minimizes (μ : Measure Plane) (u : Direction) : Prop :=
  ∀ v : Direction,μ.real (half u 0)≤μ.real (half v 0)
def offMedian (μ : Measure Plane) : Prop :=
  ∃ x : Plane,∃ u : Direction,∃ r : ℝ,μ.real (half u 0)<r ∧ ∀ v : Direction,r≤μ.real (half v (dot v x))

theorem law_minimizes (p : Bits) (u : Direction) :
    minimizes (law p) u ↔ ∀ v : Direction,mass p u 0≤mass p v 0 := by
  unfold minimizes mass; simp only [law_half,div_le_div_iff_of_pos_right (norm_pos p)]

theorem origin_offMedian (p : Bits) : offMedian (law p) := by
  obtain ⟨x,r,lt,all⟩ := off_median p
  refine ⟨x,left,r/normalizer base p,?_,?_⟩
  · rw [law_half,div_lt_div_iff_of_pos_right (norm_pos p)]
    change mass p left 0<r
    exact (mass_exact (fun _ hz => left_factor p hz)).trans_lt lt
  · intro v; rw [law_half,div_le_div_iff_of_pos_right (norm_pos p)]
    exact all v

/-- No sequence of measurable, possibly randomized tests on n independent planar samples
is pointwise consistent for uniqueness of the minimizing direction at an off-median query.
The impossibility already holds at the fixed query zero and for Gaussian tails. -/
theorem no_iid_test (test : (n : ℕ) → Sample n → ℝ) (mt : ∀ n,Measurable (test n))
    (range : ∀ n x,0≤test n x ∧ test n x≤1) :
    ¬ (∀ μ : Measure Plane,IsProbabilityMeasure μ → gaussianTails μ → offMedian μ →
      ((∃! u,minimizes μ u) → Tendsto (fun n => acceptance μ (test n)) atTop (𝓝 1)) ∧
      (¬(∃! u,minimizes μ u) → Tendsto (fun n => acceptance μ (test n)) atTop (𝓝 0))) := by
  intro h
  apply no_consistent (fun n p => acceptance (law p) (test n)) (fun n => acceptance_cont _ (mt n) (range n))
  have spec (p : Bits) : (∃! u,minimizes (law p) u) ↔ infinitelyActive p := by
    simp only [law_minimizes]; exact unique_origin p
  have res (p : Bits) := h (law p) inferInstance (law_admissible p) (origin_offMedian p)
  exact ⟨fun p hp => (res p).1 ((spec p).2 hp),fun p hp => (res p).2 fun e => hp ((spec p).1 e)⟩

end TukeyTesting
