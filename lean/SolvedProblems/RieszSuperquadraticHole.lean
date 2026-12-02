module
public import SolvedProblems.RieszAnnulusDrift
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Set Filter MeasureTheory Topology

/-- Uniform strict descent of the actual averaged potential near the origin. This bound
allows source radii arbitrarily close to zero and only assumes the radial averages exist. -/
theorem superquadratic_field_descends (ν:Measure ℝ) [IsProbabilityMeasure ν] {R α:ℝ}
    (γ:ℝ) (hR:0<R) (hα:2<α) (support:∀ᵐ z∂ν,z∈Ioc 0 R)
    (ki:∀ r:ℝ,0<r→Integrable (logKernel r) ν) :
    ∃ δ:ℝ,0<δ ∧ StrictAntiOn (logField ν id α γ) (Ioc 0 δ) := by
  have p := sub_pos.mpr hα
  let c := 1/(12*R^2)
  have cp : 0<c := by dsimp [c];positivity
  have ct : Continuous (fun x:ℝ=>γ*α*x^(α-2)) :=
    continuous_const.mul (continuous_id.rpow_const fun _=>Or.inr p.le)
  have nh : ∀ᶠ x:ℝ in 𝓝 0,γ*α*x^(α-2)<c := by
    have hc : γ*α*(0:ℝ)^(α-2)<c := by simpa [zero_rpow p.ne'] using cp
    exact (ct.continuousAt (x:=0)) (Iio_mem_nhds hc)
  obtain ⟨ε,he,sub⟩:=Metric.mem_nhds_iff.mp nh
  let δ := min (ε/2) R
  have pd : 0<δ := lt_min (by linarith) hR
  refine ⟨δ,pd,?_⟩
  intro r hr s hs hrs
  have ds (x:ℝ) (hx:x∈Icc r s) : 0<x := hr.1.trans_le hx.1
  let A := fun x:ℝ=>γ*x^α-x^2/(24*R^2)
  let v := fun x:ℝ=>γ*α*x^(α-1)-2*x/(24*R^2)
  have d (x) (hx:0<x) : HasDerivAt A (v x) x := by
    convert ((hasDerivAt_rpow_const (x:=x) (p:=α) (Or.inl hx.ne')).const_mul γ).sub
      (((hasDerivAt_id x).pow 2).div_const (24*R^2)) using 1
    · rfl
    · simp [v];ring
  obtain ⟨x,hx,hx'⟩:=exists_hasDerivAt_eq_slope A v hrs
    (fun x hx=>(d x (ds x hx)).continuousAt.continuousWithinAt) (fun x hx=>d x (hr.1.trans hx.1))
  have px:=hr.1.trans hx.1
  have xe : |x|<ε := by rw [abs_of_pos px];linarith [min_le_left (ε/2) R,hs.2,hx.2]
  have i := sub (show x∈Metric.ball 0 ε by simpa [Real.dist_eq] using xe)
  have ep : x^(α-1)=x^(α-2)*x := by rw [←rpow_add_one px.ne'];congr 1;ring
  have neg : v x<0 := by
    have ii : γ*α*x^(α-2)<1/(12*R^2) := i
    have h := mul_lt_mul_of_pos_right ii px
    dsimp only [v]
    rw [ep]
    convert sub_neg.mpr h using 1 <;> ring
  have drop : A s<A r := by
    rw [hx'] at neg
    by_contra! hh
    exact (not_le_of_gt neg) (div_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr hrs).le)
  have hmono := integral_mono_ae ((ki s hs.1).add (integrable_const (s^2/(24*R^2))))
    ((ki r hr.1).add (integrable_const (r^2/(24*R^2))))
    (support.mono (fun z hz=>uniform_logKernel_drop hz.1 hz.2 hr.1 hrs (hs.2.trans (min_le_right _ _))))
  change (∫ z,logKernel s z+s^2/(24*R^2) ∂ν)≤(∫ z,logKernel r z+r^2/(24*R^2) ∂ν) at hmono
  rw [integral_add (ki s hs.1) (integrable_const _),integral_add (ki r hr.1) (integrable_const _)] at hmono
  simp only [integral_const,probReal_univ,one_smul] at hmono
  dsimp only [A] at drop
  change γ*s^α+(∫ z,logKernel s z ∂ν)<γ*r^α+(∫ z,logKernel r z ∂ν)
  linarith

theorem superquadratic_hole_of_contacts (ν:Measure ℝ) [IsProbabilityMeasure ν] {R α:ℝ}
    (γ C:ℝ) (hR:0<R) (hα:2<α) (support:∀ᵐ z∂ν,z∈Ioc 0 R)
    (ki:∀ r:ℝ,0<r→Integrable (logKernel r) ν)
    (lower:∀ r:ℝ,0<r→C≤logField ν id α γ r)
    (contact:∀ᵐ r∂ν,logField ν id α γ r=C) :
    ∃ δ:ℝ,0<δ ∧ ν.support ⊆ Ici δ := by
  obtain ⟨δ,hδ,desc⟩:=superquadratic_field_descends ν γ hR hα support ki
  refine ⟨δ,hδ,Measure.support_subset_of_isClosed isClosed_Ici ?_⟩
  filter_upwards [support,contact] with r hr hc
  apply le_of_not_gt
  intro lt
  have h := desc ⟨hr.1,lt.le⟩ ⟨hδ,le_rfl⟩ lt
  rw [hc] at h
  exact (not_lt_of_ge (lower δ hδ)) h
end RieszAnnulus
