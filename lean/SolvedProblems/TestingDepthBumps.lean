module

public import SolvedProblems.TestingDepthBaire
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace TukeyTesting
open Filter Set MeasureTheory Topology
abbrev Plane := ℝ × ℝ
def bump (c : Plane) (r : ℝ) (z : Plane) : ℝ :=
  max 0 (1-(|z.1-c.1|+|z.2-c.2|)/r)
theorem bump_cont (c : Plane) (r : ℝ) : Continuous (bump c r) := by unfold bump; fun_prop
theorem bump_bounds (c z : Plane) {r : ℝ} (hr : 0≤r) : 0≤bump c r z ∧ bump c r z≤1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr))⟩
theorem bump_center (c : Plane) (r : ℝ) : bump c r c=1 := by simp [bump]
theorem bump_support {c z : Plane} {r : ℝ} (hr : 0<r) (h : 0<bump c r z) :
    |z.1-c.1|+|z.2-c.2|<r := by
  unfold bump at h
  have t := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have : (|z.1-c.1|+|z.2-c.2|)/r<1 := by linarith
  simpa using (div_lt_iff₀ hr).mp this

def scale (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem scale_pos (n) : 0<scale n := by unfold scale; positivity
theorem scale_le_one (n) : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem scale_sum : HasSum scale 2 := by
  unfold scale
  convert hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num) using 1 <;> norm_num [scale]

def fixed : Plane → ℝ := bump (1,0) (1/2)
def pair (n : ℕ) (z : Plane) : ℝ :=
  (bump (scale n,1) (scale n/2) z + bump (scale n,-1) (scale n/2) z)/2
theorem pair_bounds (n : ℕ) (z : Plane) : 0≤pair n z ∧ pair n z≤1 := by
  have hp := bump_bounds (scale n,1) z (half_pos (scale_pos n)).le
  have hm := bump_bounds (scale n,-1) z (half_pos (scale_pos n)).le
  unfold pair; constructor <;> linarith
def term (p : Bits) (n : ℕ) (z : Plane) := if p n then scale n*pair n z else 0
theorem term_bounds (p : Bits) (n : ℕ) (z : Plane) : 0≤term p n z ∧ term p n z≤scale n := by
  unfold term; split
  · exact ⟨mul_nonneg (scale_pos _).le (pair_bounds ..).1, mul_le_of_le_one_right (scale_pos _).le (pair_bounds ..).2⟩
  · exact ⟨le_rfl,(scale_pos _).le⟩

def densityFactor (p : Bits) (z : Plane) := 1+fixed z+∑' n,term p n z
theorem term_sum (p : Bits) (z : Plane) : Summable fun n => term p n z :=
  Summable.of_nonneg_of_le (fun n => (term_bounds ..).1) (fun n => (term_bounds ..).2) scale_sum.summable
theorem factor_bounds (p : Bits) (z : Plane) : 1≤densityFactor p z ∧ densityFactor p z≤4 := by
  have hf : 0≤fixed z ∧ fixed z≤1 := bump_bounds _ _ (by norm_num)
  have h0 : 0 ≤ ∑' n,term p n z := tsum_nonneg (fun n => (term_bounds p n z).1)
  have h1 := (term_sum p z).tsum_le_tsum (fun n => (term_bounds p n z).2) scale_sum.summable
  rw [scale_sum.tsum_eq] at h1
  unfold densityFactor; constructor <;> linarith
theorem factor_cont_z (p : Bits) : Continuous (densityFactor p) := by
  apply Continuous.add ((continuous_const).add (bump_cont ..))
  refine continuous_tsum ?_ scale_sum.summable ?_
  · intro n
    unfold term; split
    · apply continuous_const.mul
      exact ((bump_cont ..).add (bump_cont ..)).div_const _
    · exact continuous_const
  · intro n z; rw [Real.norm_eq_abs,abs_of_nonneg (term_bounds ..).1]; exact (term_bounds ..).2
theorem factor_cont_p (z : Plane) : Continuous (fun p => densityFactor p z) := by
  apply Continuous.add continuous_const
  refine continuous_tsum ?_ scale_sum.summable ?_
  · intro n
    let f : Bool → ℝ := fun b => if b then scale n*pair n z else 0
    exact (continuous_of_discreteTopology (f:=f)).comp (continuous_apply n)
  · intro n p; rw [Real.norm_eq_abs,abs_of_nonneg (term_bounds ..).1]; exact (term_bounds ..).2

def normalizer (μ : Measure Plane) (p : Bits) :=
  @MeasureTheory.integral Plane ℝ _ (@NormedField.toNormedSpace ℝ Real.normedField) _ μ (densityFactor p)
theorem factor_integrable (μ : Measure Plane) [IsFiniteMeasure μ] (p : Bits) : Integrable (densityFactor p) μ :=
  (integrable_const (4:ℝ)).mono' (factor_cont_z p).aestronglyMeasurable <| ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_bounds p z).1)]
    exact (factor_bounds ..).2
theorem normalizer_cont (μ : Measure Plane) [IsFiniteMeasure μ] : Continuous (normalizer μ) := by
  apply continuous_of_dominated (bound:=fun _ => (4:ℝ)) (fun p => (factor_cont_z p).aestronglyMeasurable) _ (integrable_const _) (ae_of_all _ factor_cont_p)
  intro p; apply ae_of_all; intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_bounds p z).1)]; exact (factor_bounds ..).2
theorem normalizer_bounds (μ : Measure Plane) [IsProbabilityMeasure μ] (p : Bits) :
    1≤normalizer μ p ∧ normalizer μ p≤4 := by
  have a := integral_mono (integrable_const (1:ℝ)) (factor_integrable μ p) fun z => (factor_bounds p z).1
  have b := integral_mono (factor_integrable μ p) (integrable_const (4:ℝ)) fun z => (factor_bounds p z).2
  simpa [normalizer] using And.intro a b

end TukeyTesting
