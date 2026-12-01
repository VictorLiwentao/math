module

public import SolvedProblems.InformationWeakInterior

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open Set Filter Real MeasureTheory InformationFluctuations
open scoped Topology ENNReal
theorem mean_proximity {p : ℝ→ℝ} (integr : Integrable p) {x t K : ℝ} (ht : 0<t) (hk : 0≤K)
    (osc : ∀ z∈Ioo (x-t) (x+t),|p z-p x|≤K*|z-x|) :
    |(∫z in Ioo (x-t) (x+t),p z)/(2*t)-p x|≤K*t := by
  let T:=Ioo (x-t) (x+t)
  have len : volume.real T=2*t := by rw [volume_real_Ioo_of_le (by linarith)];ring
  have fin : volume T<∞ := measure_Ioo_lt_top
  have h:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=T) (f:=fun z=>p z-p x) fin (C:=K*t) (by
    intro z hz
    rw [Real.norm_eq_abs]
    exact (osc z hz).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) hk))
  rw [integral_sub integr.integrableOn (integrableOn_const fin.ne),setIntegral_const,Real.norm_eq_abs,smul_eq_mul,len] at h
  rw [div_sub' (by positivity : 2*t≠0),abs_div,abs_of_pos (by positivity : 0<2*t),div_le_iff₀ (by positivity : 0<2*t)]
  exact h

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
  (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
  (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n))
include weak law dens mp

theorem interval_mean_converges [NullSingletonClass (μ : Measure ℝ)] (x : ℝ) {t : ℝ} (ht : 0<t) :
    Tendsto (fun n=>(∫z in Ioo (x-t) (x+t),p n z)/(2*t)) atTop
      (𝓝 ((μ : Measure ℝ).real (Ioo (x-t) (x+t))/(2*t))) := by
  let T:=Ioo (x-t) (x+t)
  have zero : (μ : Measure ℝ) (frontier T)=0 := by
    change (μ : Measure ℝ) (frontier (Ioo (x-t) (x+t)))=0
    rw [frontier_Ioo (by linarith)]
    exact Set.Finite.measure_zero (by simp) _
  have h := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) T)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak zero)
  have q : Tendsto (fun n=>(ν n : Measure ℝ).real T) atTop (𝓝 ((μ : Measure ℝ).real T)) := h
  have eq (n : ℕ) := density_real_set (mp n) (dens n).nonneg (S:=T) isOpen_Ioo.measurableSet
  simpa only [law,eq] using q.div_const (2*t)

theorem bracket_cauchy [NullSingletonClass (μ : Measure ℝ)] {x : ℝ} (hx : x∈bracket μ) : CauchySeq (fun n=>p n x) := by
  obtain ⟨r,m,K,hr,hm,hk,ev⟩:=bracket_bounds weak law dens mp hx
  rw [Metric.cauchySeq_iff]
  intro ε he
  let t:=min r (ε/(4*(K+1)))
  have hfour : 0<4*(K+1) := by positivity
  have ht : 0<t := lt_min hr (div_pos he hfour)
  have tr : t≤r := min_le_left .. 
  have kt : K*t<ε/4 := by
    have h:=(le_div_iff₀ hfour).mp (min_le_right r (ε/(4*(K+1))))
    dsimp [t] at *;nlinarith
  let A (n : ℕ):=(∫z in Ioo (x-t) (x+t),p n z)/(2*t)
  have limit := interval_mean_converges weak law dens mp x ht
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp limit.cauchySeq (ε/2) (half_pos he)
  obtain ⟨L,hL⟩:=eventually_atTop.mp ev
  have near (n : ℕ) (hn : L≤n) : |A n-p n x|≤K*t :=
    mean_proximity (dens n).integrable ht hk (fun z hz=>(hL n hn).2 z ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  refine ⟨max N L,?_⟩
  intro i hi j hj
  have distA : |A i-A j|<ε/2 := hN i ((le_max_left ..).trans hi) j ((le_max_left ..).trans hj)
  have I:=abs_le.mp (near i ((le_max_right ..).trans hi))
  have J:=abs_le.mp (near j ((le_max_right ..).trans hj))
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [(abs_lt.mp distA).1],by linarith [(abs_lt.mp distA).2]⟩

end InformationDensityLimits
