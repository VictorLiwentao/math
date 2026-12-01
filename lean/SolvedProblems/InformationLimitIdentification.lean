module

public import SolvedProblems.InformationLimitSupport
public import SolvedProblems.InformationPointwiseLimit

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open MeasureTheory Set Filter Real InformationFluctuations
open scoped Topology ENNReal
theorem identify_limit_density {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n)) (ne : (bracket μ).Nonempty) :
    ∃ q : ℝ→ℝ,Measurable q ∧ (∀ x,0≤q x) ∧ (μ : Measure ℝ)=densityMeasure q ∧
      {x|0<q x}=bracket μ ∧ ∀ x∈bracket μ,Tendsto (fun n=>p n x) atTop (𝓝 (q x)) := by
  obtain ⟨x,⟨a,b,c,e,ab,bx,xc,ce,left,right⟩⟩:=ne
  obtain ⟨M,hm,up⟩:=uniform_density_bound weak law dens mp ab (bx.trans xc) ce left right
  letI:=bound_no_atoms weak law hm up
  have dom:=dominated_measure weak law up
  let U:=bracket μ
  let F (n : ℕ):=U.indicator (p n)
  have mU:= (bracket_open μ).measurableSet
  have mF (n : ℕ) : Measurable (F n) := (mp n).indicator mU
  have existence (z : ℝ) : ∃y,Tendsto (fun n=>F n z) atTop (𝓝 y) := by
    by_cases hz:z∈U
    · simpa only [F,indicator_of_mem hz] using cauchySeq_tendsto_of_complete (bracket_cauchy weak law dens mp hz)
    · exact ⟨0,by simpa [F,hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))⟩
  choose q lim using existence
  have mq:=measurable_of_tendsto_metrizable mF (tendsto_pi_nhds.mpr lim)
  have nF (n : ℕ) (z : ℝ) : 0≤F n z := indicator_nonneg (fun y _=>(dens n).nonneg y) _
  have nq (z : ℝ) : 0≤q z := ge_of_tendsto (lim z) (Eventually.of_forall (fun n=>nF n z))
  have fbound : ∀ᶠ n in atTop,∀ z,F n z≤M := by
    filter_upwards [up] with n hn z
    by_cases hz:z∈U <;> simp [F,hz,hn,hm.le]
  have qbound (z : ℝ) : q z≤M := le_of_tendsto (lim z) (fbound.mono fun _ h=>h z)
  have inside (z : ℝ) (hz : z∈U) : Tendsto (fun n=>p n z) atTop (𝓝 (q z)) := by
    simpa only [F,indicator_of_mem hz] using lim z
  refine ⟨q,mq,nq,?_,?_,inside⟩
  · apply Measure.ext_of_Ioc
    intro A B AB
    let J:=Ioc A B
    have fin : volume J≠∞ := measure_Ioc_lt_top.ne
    have integ : IntegrableOn q J := Measure.integrableOn_of_bounded fin mq.aestronglyMeasurable
      (ae_of_all _ fun z=>show ‖q z‖≤M by rw [Real.norm_eq_abs,abs_of_nonneg (nq z)];exact qbound z)
    have dct:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict J) (F:=F) (f:=q)
      (fun _=>M) (Eventually.of_forall fun n=>(mF n).aestronglyMeasurable) (fbound.mono fun n h=>ae_of_all _ fun y=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (nF n y)];exact h y) (integrableOn_const fin) (ae_of_all _ lim)
    have zer:=bracket_boundary_null dom ((convex_Ioc A B).inter (bracket_convex μ))
    have pw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak zer
    have conv : Tendsto (fun n=>(ν n : Measure ℝ).real (J∩U)) atTop (𝓝 ((μ : Measure ℝ).real (J∩U))) :=
      (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) _)).comp pw
    have val (n : ℕ) : (∫z in J,F n z)=(ν n : Measure ℝ).real (J∩U) := by
      rw [law,density_real_set (mp n) (dens n).nonneg (measurableSet_Ioc.inter mU)]
      exact setIntegral_indicator mU
    simp only [val] at dct
    have leq:=tendsto_nhds_unique conv dct
    rw [Measure.real,measure_inter_conull bracket_full] at leq
    rw [←ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℝ) J),leq,densityMeasure,withDensity_apply _ measurableSet_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal integ (ae_of_all _ nq)
  · ext z
    by_cases hz:z∈U
    · have ⟨r,m,K,hr,hm,_,low⟩:=bracket_bounds weak law dens mp hz
      have lo : m≤q z := ge_of_tendsto (inside z hz) (low.mono fun _ h=>h.1 z ⟨by linarith,by linarith⟩)
      exact iff_of_true (hm.trans_le lo) hz
    · have zero : q z=0 := tendsto_nhds_unique (lim z) (by simpa [F,hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)))
      simp [hz,zero,U] at *

end InformationDensityLimits
