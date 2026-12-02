module
public import SolvedProblems.RieszAnnulusVariations
public import SolvedProblems.RieszAnnulusSupportLaw
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Set Filter Topology MeasureTheory
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

/-- The logarithmic shell singularity prevents an equilibrium supported on a single
positive sphere, even when its radius is stationary for global dilations. -/
theorem no_single_shell (μ:Measure T) [IsProbabilityMeasure μ] {z:T→ℝ} (zc:Continuous z)
    {a:ℝ} (ha:0<a) (constant:∀ t,z t=a) (α γ:ℝ)
    (ma:IsMinOn (logField μ z α γ) (Ioi 0) a) : False := by
  let q:=logFlux μ z α γ
  let F:=logField μ z α γ
  have zp (t) : 0<z t := constant t ▸ ha
  have fd (r) (hr:0<r) := logField_deriv μ zc zp α γ hr
  have q0 : q a=0 := by
    have h := (ma.isLocalMin (Ioi_mem_nhds ha)).hasDerivAt_eq_zero (fd a ha)
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 ha.ne')
  let A:=fun r:ℝ=>γ*α*(α+1)*r^α
  have ac : ContinuousOn A (Icc a (a+1)) := continuousOn_const.mul
    (continuousOn_id.rpow_const (fun x hx=>Or.inl (ha.trans_le hx.1).ne'))
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn ac
  let δ:=min 1 (exp (log (2*a)-2*(|M|+1)))
  have pd : 0<δ := lt_min zero_lt_one (exp_pos _)
  let b:=a+δ
  have ab : a<b := by dsimp [b];linarith
  let D := fun r=>A r-r^2*shellAverage r a
  have d (r) (hr:r∈Ioo a b) : HasDerivAt q (D r) r := by
    have h:=logFlux_deriv μ zc zp ha.le (b:=b) (fun t=>Or.inl (constant t).le) α γ hr
    simpa only [constant,integral_const,probReal_univ,one_smul] using h
  have neg (r) (hr:r∈Ioo a b) : D r<0 := by
    have rp:=ha.trans hr.1
    have hs : r≤a+1 := by dsimp [b] at hr;linarith [min_le_left 1 (exp (log (2*a)-2*(|M|+1))),hr.2]
    have bound : A r≤|M| := (le_abs_self _).trans (((hM r ⟨hr.1.le,hs⟩):‖A r‖≤M).trans (le_abs_self _))
    have eps : r-a<exp (log (2*a)-2*(|M|+1)) := by
      dsimp [b] at hr
      linarith [hr.2,min_le_right 1 (exp (log (2*a)-2*(|M|+1)))]
    have lr : log (r-a)<log (2*a)-2*(|M|+1) := by simpa using log_lt_log (sub_pos.mpr hr.1) eps
    have lg : log (2*a)≤log (r+a) := log_le_log (by positivity) (by linarith [hr.1])
    have hdiff : 2*(|M|+1)<log (r+a)-log (r-a) := by linarith
    have hpr : r^2*shellAverage r a=(r/(2*a))*(log (r+a)-log (r-a)) := by
      rw [shellAverage_log ha hr.1];field_simp
    have hhalf : 1/2≤r/(2*a) := by rw [le_div_iff₀ (by positivity)];linarith [hr.1]
    have hp := mul_le_mul_of_nonneg_right hhalf (show 0≤log (r+a)-log (r-a) by linarith [abs_nonneg M])
    dsimp only [D];rw [hpr];linarith
  have fc : ContinuousOn F (Icc a b) := fun x hx=>(fd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have qc : ContinuousOn q (Icc a b) := (logFlux_continuousOn μ zc zp α γ).mono (fun x hx=>ha.trans_le hx.1)
  obtain ⟨x,hx,h⟩:=interval_mvt F (fun x=>q x/x^2) fc (fun x hx=>fd x (ha.trans hx.1)) le_rfl ab le_rfl
  obtain ⟨y,hy,dy⟩:=interval_mvt q D qc d le_rfl hx.1 hx.2.le
  have n:=neg y ⟨hy.1,hy.2.trans hx.2⟩
  rw [dy,q0,sub_zero] at n
  have nx : q x<0 := lt_of_not_ge (fun he=>(not_le_of_gt n) (div_nonneg he (sub_pos.mpr hx.1).le))
  have nd : q x/x^2<0 := div_neg_of_neg_of_pos nx (sq_pos_of_pos (ha.trans hx.1))
  rw [h] at nd
  exact (not_le_of_gt nd) (div_nonneg (sub_nonneg.mpr (isMinOn_iff.mp ma b (ha.trans ab))) (sub_pos.mpr ab).le)
end RieszAnnulus
