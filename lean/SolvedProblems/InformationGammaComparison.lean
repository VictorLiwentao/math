module

public import SolvedProblems.SharpRadiusGamma
public import SolvedProblems.InformationAffineProfile
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real Set InformationFluctuations
open scoped ENNReal
def erlang (d : ℕ) := gammaMeasure ((d:ℝ)+1) 1
instance (d : ℕ) : IsProbabilityMeasure (erlang d) := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one

def erlangDensity (d : ℕ) := (Ioi (0:ℝ)).indicator (fun x=>exp (-x)*x^d/(d.factorial:ℝ))
theorem erlangDensity_meas (d : ℕ) : Measurable (erlangDensity d) := Measurable.indicator (by fun_prop) measurableSet_Ioi
theorem erlangDensity_nonneg (d : ℕ) (x : ℝ) : 0≤erlangDensity d x := indicator_nonneg (fun x (h : 0<x)=>by positivity) x

theorem erlang_density (d : ℕ) : erlang d=densityMeasure (erlangDensity d) := by
  apply withDensity_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  change ENNReal.ofReal (gammaPDFReal ((d:ℝ)+1) 1 x)=ENNReal.ofReal (erlangDensity d x)
  congr 1;rcases lt_or_gt_of_ne hx with lo|pos
  · simp [gammaPDFReal,erlangDensity,indicator_apply,lo.not_ge,not_lt.mpr lo.le]
  · simp [gammaPDFReal,erlangDensity,indicator_apply,pos,pos.le,Real.Gamma_nat_eq_factorial,div_eq_mul_inv];ring

theorem erlang_moment (d k : ℕ) :
    Integrable (fun x : ℝ=>x^k) (erlang d) ∧ (∫x,x^k ∂erlang d)=((d+k).factorial:ℝ)/(d.factorial:ℝ) := by
  rw [erlang_density,density_integral (erlangDensity_meas d) (erlangDensity_nonneg d),
    density_integrable (erlangDensity_meas d) (erlangDensity_nonneg d)]
  have eq : (fun x : ℝ=>erlangDensity d x*x^k)=(Ioi 0).indicator (fun x=>IsotropicRadius.gammaTerm (d+k) x/(d.factorial:ℝ)) := by
    funext x;by_cases h:0<x <;> simp [erlangDensity,indicator_apply,h,IsotropicRadius.gammaTerm,pow_add] <;> ring
  rw [eq,integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi,integral_div,IsotropicRadius.gamma_eval]
  exact ⟨(IsotropicRadius.gamma_integrable _).div_const _,rfl⟩

theorem erlang_stats (d : ℕ) : MemLp id 2 (erlang d) ∧ (∫x,x ∂erlang d)=(d:ℝ)+1 ∧ variance id (erlang d)=(d:ℝ)+1 := by
  have h1:=(erlang_moment d 1).2
  have h2:=erlang_moment d 2
  have fac : (d.factorial:ℝ)≠0:=by positivity
  have mean : (∫x,x ∂erlang d)=(d:ℝ)+1 := by simpa [Nat.factorial_succ,fac] using h1
  have lp : MemLp id 2 (erlang d) := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2.1
  refine ⟨lp,mean,?_⟩
  rw [variance_eq_sub lp]
  change (∫x,x^2 ∂erlang d)-(∫x,x ∂erlang d)^2=_
  rw [h2.2,mean,Nat.factorial_succ,Nat.factorial_succ];push_cast;field_simp;ring

theorem exponential_erlang : exponentialLaw=erlang 0 := by
  rw [erlang_density];unfold exponentialLaw
  apply withDensity_congr_ae
  filter_upwards with x
  by_cases p:0<x <;> simp [exponentialKernel,erlangDensity,indicator_apply,p,ENNReal.ofReal]

def shift (μ : Measure ℝ) (b : ℝ) := μ.map (fun x=>x+b)
theorem shift_density {p : ℝ→ℝ} (mp : Measurable p) (b : ℝ) :
    shift (densityMeasure p) b=densityMeasure (fun x=>p (x-b)) := by
  simpa [shift,densityMeasure,sub_eq_add_neg,add_comm] using affine_density_image (-b) (r:=1) zero_lt_one mp.real_toNNReal.coe_nnreal_ennreal

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) : IsProbabilityMeasure (shift μ b) :=
  (Measure.isProbabilityMeasure_map_iff (μ:=μ) (f:=fun x : ℝ=>x+b) (by fun_prop)).mpr inferInstance

theorem shift_stats {μ : Measure ℝ} [IsProbabilityMeasure μ] (lp : MemLp id 2 μ) (b : ℝ) :
    MemLp id 2 (shift μ b) ∧ (∫x,x ∂shift μ b)=(∫x,x ∂μ)+b ∧ variance id (shift μ b)=variance id μ := by
  have m : Measurable (fun x : ℝ=>x+b):=measurable_id.add measurable_const
  have int:=lp.integrable (by norm_num)
  refine ⟨(memLp_map_measure_iff measurable_id.aestronglyMeasurable m.aemeasurable).mpr (lp.add (memLp_const _)),?_,?_⟩
  · rw [shift,integral_map (f:=fun z : ℝ=>z) m.aemeasurable measurable_id.aestronglyMeasurable,integral_add (f:=fun x : ℝ=>x) (g:=fun _ : ℝ=>b) int (integrable_const _),integral_const];simp
  · rw [shift,variance_map measurable_id.aemeasurable m.aemeasurable]
    exact variance_add_const measurable_id.aestronglyMeasurable _

end InformationTransport
