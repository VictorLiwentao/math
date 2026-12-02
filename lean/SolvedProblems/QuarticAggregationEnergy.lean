module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace QuarticAggregation
open Set MeasureTheory Real Metric
open scoped ENNReal
def raw (b r : ℝ) := r^4/4-(if b=0 then log r else r^b/b)
def cost (b r : ℝ) : ℝ≥0∞ := if r=0 ∧ b≤0 then ⊤ else ENNReal.ofReal (raw b r-raw b 1)

theorem raw_derivative (b : ℝ) {r : ℝ} (rp : 0<r) : HasDerivAt (raw b) (r^3-r^(b-1)) r := by
  have hd := (hasDerivAt_pow 4 r).div_const 4
  by_cases z : b=0
  · subst b
    rw [show raw 0 = (fun t : ℝ => t^4/4)-Real.log from funext (fun x => by simp [raw])]
    simpa [Real.rpow_neg_one] using hd.sub (Real.hasDerivAt_log rp.ne')
  · rw [show raw b = (fun t : ℝ => t^4/4)-(fun t : ℝ => t^b/b) from funext (fun x => by simp [raw,z])]
    convert hd.sub ((Real.hasDerivAt_rpow_const (x:=r) (p:=b) (Or.inl rp.ne')).div_const b) using 1 <;> norm_num <;> field_simp
theorem raw_minimum {b r : ℝ} (bl : b<4) (rp : 0<r) : raw b 1≤raw b r := by
  by_cases le : r≤1
  · apply (antitoneOn_of_deriv_nonpos (convex_Icc r 1) ?_ ?_ ?_) ⟨le_rfl,le⟩ ⟨le,le_rfl⟩ le
    · exact fun x hx => (raw_derivative b (rp.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc];exact fun x hx => (raw_derivative b (rp.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(raw_derivative b (rp.trans hx.1)).deriv]
      apply sub_nonpos.mpr
      rw [←rpow_natCast x 3]
      exact rpow_le_rpow_of_exponent_ge (rp.trans hx.1) hx.2.le (by norm_num;linarith)
  · have le := le_of_not_ge le
    apply (monotoneOn_of_deriv_nonneg (convex_Icc 1 r) ?_ ?_ ?_) ⟨le_rfl,le⟩ ⟨le,le_rfl⟩ le
    · exact fun x hx => (raw_derivative b (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc];exact fun x hx => (raw_derivative b (zero_lt_one.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(raw_derivative b (zero_lt_one.trans hx.1)).deriv]
      apply sub_nonneg.mpr
      rw [←rpow_natCast x 3]
      exact rpow_le_rpow_of_exponent_le hx.1.le (by norm_num;linarith)

theorem cost_real_eq {b r : ℝ} (bl : b<4) (rn : 0≤r) (regular : r≠0 ∨ 0<b) :
    (cost b r).toReal=raw b r-raw b 1 := by
  rw [cost,if_neg (by rcases regular with h|h <;> simp [*])]
  apply ENNReal.toReal_ofReal
  apply sub_nonneg.mpr
  by_cases z : r=0
  · subst r
    have p : 0<b := regular.resolve_left (by simp)
    simp only [raw,Real.zero_rpow p.ne',Real.one_rpow,if_neg p.ne']
    have t : (1:ℝ)/4<1/b := one_div_lt_one_div_of_lt p bl
    norm_num [one_div] at *
    linarith
  exact raw_minimum bl (lt_of_le_of_ne rn (Ne.symm z))

/-- The extended pair energy, after subtracting W(1) from the kernel. The
positive constant factor 1/2 in the customary energy does not change minimizers. -/
def energy {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻x,∫⁻y,cost b (dist x y) ∂μ ∂μ
def minimizes {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (b : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → energy b μ≤energy b ν

theorem cost_one (b : ℝ) : cost b 1=0 := by simp [cost]
theorem cost_zero_infinite {b : ℝ} (bb : b≤0) : cost b 0=⊤ := by simp [cost,bb]
theorem cost_zero_pos {b : ℝ} (bp : 0<b) (bl : b<4) : 0<cost b 0 ∧ cost b 0≠⊤ := by
  have l := one_div_lt_one_div_of_lt bp bl
  simp only [cost,not_le_of_gt bp,and_false,if_false,raw,if_neg bp.ne',Real.zero_rpow bp.ne',Real.one_rpow]
  constructor
  · apply ENNReal.ofReal_pos.mpr
    norm_num [one_div] at *
    linarith
  · exact ENNReal.ofReal_ne_top

theorem atom_forces_infinite {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {b : ℝ} (bb : b≤0) (μ : Measure E) (x : E) (hx : μ {x}≠0) : energy b μ=⊤ := by
  have s (f : E→ℝ≥0∞) : μ {x}* f x ≤∫⁻y,f y ∂μ := by
    calc _ = ∫⁻y in ({x}:Set E),f y ∂μ := by rw [Measure.restrict_singleton,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
         _ ≤ _ := setLIntegral_le_lintegral _ _
  have h : (∫⁻y,cost b (dist x y) ∂μ)=⊤ := top_unique (by simpa [cost_zero_infinite bb,hx] using s (fun y => cost b (dist x y)))
  exact top_unique (by simpa [energy,h,hx] using s (fun z => ∫⁻y,cost b (dist z y) ∂μ))

def twoPoints {E : Type*} [MeasurableSpace E] (x y : E) : Measure E := (2:ℝ≥0∞)⁻¹ • Measure.dirac x+(2:ℝ≥0∞)⁻¹ • Measure.dirac y
theorem twoPoints_probability {E : Type*} [MeasurableSpace E] (x y : E) : IsProbabilityMeasure (twoPoints x y) := by
  constructor
  simpa [twoPoints,div_eq_mul_inv] using ENNReal.add_halves 1
theorem twoPoints_energy {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {x y : E} (xy : dist x y=1) (b : ℝ) : energy b (twoPoints x y)=(2:ℝ≥0∞)⁻¹*cost b 0 := by
  simp only [energy,twoPoints,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac,
    dist_self,xy,show dist y x=1 by rw [dist_comm,xy],cost_one,mul_zero,add_zero,zero_add]
  rw [←add_mul,show (2:ℝ≥0∞)⁻¹+2⁻¹=1 by simpa [div_eq_mul_inv] using ENNReal.add_halves 1,one_mul]
theorem point_mass_not_minimizer {E : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {b : ℝ} (bp : 0<b) (bl : b<4) (a x y : E) (xy : dist x y=1) : ¬minimizes b (Measure.dirac a) := by
  intro m
  have e := m.2 _ (twoPoints_probability x y)
  have hd : energy b (Measure.dirac a)=cost b 0 := by simp [energy]
  rw [hd,twoPoints_energy xy] at e
  have co := cost_zero_pos bp bl
  have lt : (2:ℝ≥0∞)⁻¹*cost b 0<1*cost b 0 := (show (2:ℝ≥0∞)⁻¹*cost b 0 < 1*cost b 0 by simpa [div_eq_mul_inv,mul_comm] using ENNReal.half_lt_self co.1.ne' co.2)
  exact (by simpa using lt : (2:ℝ≥0∞)⁻¹*cost b 0<cost b 0).not_ge e
end QuarticAggregation
