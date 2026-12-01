module

public import SolvedProblems.InformationUniformTails
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open Set MeasureTheory Real Filter InformationFluctuations
open scoped Topology

theorem exp_moment_integrable {c : ℝ} (hc : 0<c) :
    Integrable (fun x : ℝ=>|x| *exp (-c*|x|)) := by
  have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (by norm_num) (by norm_num) hc
  have pos : IntegrableOn (fun x : ℝ=>|x| *exp (-c*|x|)) (Ioi 0) := by
    refine (show IntegrableOn (fun x : ℝ=>x*exp (-c*x)) (Ioi 0) from by simpa using h).congr_fun ?_ measurableSet_Ioi
    intro x hx;simp [abs_of_pos hx]
  rw [←integrableOn_univ,←@Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,pos⟩
  rw [←(Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def,neg_preimage,neg_Iio] using pos

def excess (R x : ℝ) := max (|x|-R) 0
theorem excess_continuous (R : ℝ) : Continuous (excess R) := (continuous_abs.sub continuous_const).max continuous_const
theorem excess_bounds {R : ℝ} (hR : 0≤R) (x : ℝ) : 0≤excess R x ∧ excess R x≤|x| :=
  ⟨le_max_right ..,max_le (by linarith) (abs_nonneg _)⟩

theorem excess_integrable {ν : Measure ℝ} (int : Integrable id ν) {R : ℝ} (hR : 0≤R) : Integrable (excess R) ν :=
  int.abs.mono' (excess_continuous R).measurable.aestronglyMeasurable (ae_of_all _ (fun x=>by
    simpa [Real.norm_eq_abs,abs_of_nonneg (excess_bounds hR x).1] using (excess_bounds hR x).2))

theorem excess_small {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n)) (int : ∀n,Integrable id (ν n : Measure ℝ))
    {ε : ℝ} (he : 0<ε) :
    ∃R : ℝ,0≤R ∧ ∀ᶠ n in atTop,(∫x,excess R x ∂(ν n : Measure ℝ))≤ε := by
  obtain ⟨A,K,c,hA,hK,hc,tail⟩:=weak_uniform_tails weak law dens mp
  let g (x : ℝ):=K*(|x| *exp (-c*|x|))
  have ig : Integrable g := (exp_moment_integrable hc).const_mul K
  let f (j : ℕ) := {x : ℝ|(j:ℝ)< |x|}.indicator g
  have ms (j : ℕ) : MeasurableSet {x : ℝ|(j:ℝ)< |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  have zero : Tendsto (fun j=>∫x,f j x) atTop (𝓝 0) := by
    rw [←integral_zero (α:=ℝ) (μ:=volume) (G:=ℝ)]
    apply tendsto_integral_of_dominated_convergence g (fun j=>(ig.indicator (ms j)).aestronglyMeasurable)
      ig (F:=f) (f:=fun _ : ℝ=> (0 : ℝ)) (fun j=>ae_of_all _ (fun x=>?_)) (ae_of_all _ (fun x=>?_))
    · have ng : 0≤g x := by dsimp [g];positivity
      by_cases h:(j:ℝ)< |x| <;> simp [f,indicator_apply,h,Real.norm_eq_abs,abs_of_nonneg ng,ng]
    · apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |x|] with n hn
      simp [f,indicator_apply,not_lt.mpr hn]
  obtain ⟨j,hj,ja⟩:=( (zero.eventually_lt_const he).and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop A)).exists
  refine ⟨j,Nat.cast_nonneg _,?_⟩
  filter_upwards [tail] with n hn
  rw [law,density_integral (mp n) (dens n).nonneg]
  apply le_trans _ hj.le
  apply integral_mono ((density_integrable (mp n) (dens n).nonneg _).mp (law n ▸ excess_integrable (int n) (Nat.cast_nonneg j))) (ig.indicator (ms j))
  intro x
  change p n x*excess j x≤f j x
  by_cases h:(j:ℝ)< |x|
  · rw [show f j x=g x from indicator_of_mem (s:={x : ℝ|(j:ℝ)< |x|}) h _]
    dsimp only [g]
    have he' := excess_bounds (Nat.cast_nonneg j) x
    calc p n x*excess j x ≤ (K*exp (-c*|x|))*|x| := mul_le_mul (hn x (ja.trans_lt h)) he'.2 he'.1 (by positivity)
         _ = _ := by ring
  · simp [f,indicator_apply,h,excess,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
end InformationDensityLimits
