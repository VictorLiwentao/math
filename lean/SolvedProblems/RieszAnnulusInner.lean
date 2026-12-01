module
public import SolvedProblems.RieszRadiusInterval
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Set Filter MeasureTheory Topology

theorem strictMono_exterior {c h:ℝ} (hc:0≤c) : StrictMonoOn (logShell c h) (Iio h) := by
  intro x hx y hy hxy
  let b := fun j:ℕ=>exp ((-2-2*j)*h)/(2*(j:ℝ)+1)
  let k := fun j:ℕ=>c+2*j
  have bp (j) : 0<b j := by dsimp [b];positivity
  have kp (j) : 0≤k j := by dsimp [k];positivity
  have hsx := exterior_series c h x hx
  have hsy := exterior_series c h y hy
  have leq (j) : b j*exp (k j*x)≤b j*exp (k j*y) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le (kp j))) (bp j).le
  have ltq : b 1*exp (k 1*x)<b 1*exp (k 1*y) :=
    mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (by dsimp [k];norm_num;linarith))) (bp 1)
  have h := hsx.summable.tsum_lt_tsum leq ltq hsy.summable
  rwa [hsx.tsum_eq,hsy.tsum_eq] at h

/-- The radial comparison at the origin only needs the Euler potential to be continuous
at positive radii. The flux itself extends continuously to the origin. -/
theorem no_inner_minimum {b:ℝ} (F q D : ℝ→ℝ)
    (Fc : ∀ x∈Ioc 0 b,ContinuousAt F x) (qc:ContinuousOn q (Icc 0 b))
    (Fv : ∀ x∈Ioo 0 b,HasDerivAt F (q x/x^2) x) (qD : ∀ x∈Ioo 0 b,HasDerivAt q (D x) x)
    (nn:∀ x∈Ioo 0 b,0≤F x) (Fb:F b=0) (qa:q 0=0) (qb:q b=0)
    (hn:∃ x∈Ioo 0 b,D x≠0)
    (noRise:∀ x y:ℝ,0<x→x<y→y<b→D x<0→D y≤0) : False := by
  let v := fun x=>q x/x^2
  have qv (x) (hx:x∈Ioo 0 b) : q x=x^2*v x := by dsimp [v];field_simp [hx.1.ne']
  obtain ⟨x,hx,hpos⟩:=pos_of_flux F v q (fun x=>x^2) D Fv qv qD nn hn
  obtain ⟨j,hj,vj⟩:=exists_hasDerivAt_eq_slope F v hx.2
    (fun y hy=>(Fc y ⟨hx.1.trans_le hy.1,hy.2⟩).continuousWithinAt)
    (fun y hy=>Fv y ⟨hx.1.trans hy.1,hy.2⟩)
  have ja : j∈Ioo 0 b:=⟨hx.1.trans hj.1,hj.2⟩
  have nj : q j<0 := by rw [qv j ja,vj,Fb];exact mul_neg_of_pos_of_neg (sq_pos_of_pos ja.1) (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.2))
  obtain ⟨y,hy,dy⟩:=interval_mvt q D qc qD le_rfl ja.1 ja.2.le
  obtain ⟨z,hz,dz⟩:=interval_mvt q D qc qD ja.1.le ja.2 le_rfl
  have ny : D y<0 := by rw [dy,qa,sub_zero];exact div_neg_of_neg_of_pos nj (sub_pos.mpr ja.1)
  have pz : 0<D z := by rw [dz,qb];exact div_pos (by linarith) (sub_pos.mpr ja.2)
  exact (not_le_of_gt pz) (noRise y z hy.1 (hy.2.trans hz.1) hz.2 ny)

variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

theorem logFlux_zero (μ:Measure T) [IsFiniteMeasure μ] (z:T→ℝ) {α:ℝ} (hα:0<α) (γ:ℝ) :
    logFlux μ z α γ 0=0 := by
  have q0 (u:ℝ) : shellFlux u 0=0 := by simp [shellFlux,radialNumerator,logPrimitive,log_neg_eq_log]
  simp [logFlux,q0,zero_rpow (by linarith : α+1≠0)]

theorem no_subquadratic_inner_contact (μ:Measure T) [IsProbabilityMeasure μ] {z:T→ℝ}
    (zc:Continuous z) (zp:∀ t,0<z t) {α:ℝ} (hp:0<α) (ht:α≤2) (γ:ℝ)
    {a:ℝ} (ha:0<a) (outside:∀ t,a≤z t) (ma:IsMinOn (logField μ z α γ) (Ioi 0) a) : False := by
  let P := fun x => ∫ t,logShell (2-α) (log (z t)) (log x) ∂μ
  let D := fun x=>x^α*(γ*α*(α+1)-P x)
  have pi {x} (hx:x∈Ioo 0 a) : Integrable (fun t=>logShell (2-α) (log (z t)) (log x)) μ := by
    apply compact_integrable
    simp only [logShell,exp_log hx.1,exp_log (zp _)]
    apply continuous_const.mul
    exact shellAverage_source_continuous zc zp hx.1 (fun t=>(hx.2.trans_le (outside t)).ne)
  have mono : StrictMonoOn P (Ioo 0 a) := by
    intro x hx y hy hxy
    let f := fun t=>logShell (2-α) (log (z t)) (log x)
    let g := fun t=>logShell (2-α) (log (z t)) (log y)
    have lt (t) : f t<g t := strictMono_exterior (sub_nonneg.mpr ht)
      (log_lt_log hx.1 (hx.2.trans_le (outside t))) (log_lt_log hy.1 (hy.2.trans_le (outside t))) (log_lt_log hx.1 hxy)
    have hpos : 0 < ∫ t,g t-f t ∂μ := by
      apply (integral_pos_iff_support_of_nonneg (fun t=>(sub_pos.mpr (lt t)).le) ((pi hy).sub (pi hx))).2
      rw [show Function.support (fun t=>g t-f t)=univ from eq_univ_of_forall (fun t=>(sub_pos.mpr (lt t)).ne'),measure_univ]
      exact zero_lt_one
    rw [integral_sub (f:=g) (g:=f) (pi hy) (pi hx)] at hpos
    exact sub_pos.mp hpos
  let F := logField μ z α γ
  let q := logFlux μ z α γ
  have fd {r:ℝ} (hr:0<r) := logField_deriv μ zc zp α γ hr
  have qa : q a=0 := by
    have h := (ma.isLocalMin (Ioi_mem_nhds ha)).hasDerivAt_eq_zero (fd ha)
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 ha.ne')
  apply no_inner_minimum (fun r=>F r-F a) q D
  · exact fun r hr=>((fd hr.1).sub_const _).continuousAt
  · have cont := compact_integral_continuous μ (fun r t=>shellFlux (z t) r) (flux_joint zc zp)
    exact ((continuous_const.mul (continuous_id.rpow_const fun _=>Or.inr (by linarith : 0≤α+1))).add cont).continuousOn
  · exact fun r hr=>(fd hr.1).sub_const _
  · intro r hr
    have d := logFlux_deriv μ zc zp (a:=0) le_rfl (fun t=>Or.inr (outside t)) α γ hr
    have ep : exp ((2-α)*log r)=r^(2-α) := by rw [rpow_def_of_pos hr.1,mul_comm]
    have prod : r^α*r^(2-α)=r^2 := by rw [←rpow_add hr.1,add_sub_cancel];norm_num
    dsimp only [D,P,logShell]
    simp only [exp_log hr.1,exp_log (zp _),integral_const_mul,ep]
    convert d using 1 <;> linear_combination -(∫ t,shellAverage r (z t) ∂μ)*prod
  · exact fun r hr=>sub_nonneg.mpr (isMinOn_iff.mp ma r hr.1)
  · exact sub_self _
  · exact logFlux_zero μ z hp γ
  · exact qa
  · by_contra! hz
    have eq (x) (hx:x∈Ioo 0 a) : P x=γ*α*(α+1) := by
      have h := hz x hx
      dsimp only [D] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (rpow_pos_of_pos hx.1 _).ne')).symm
    have h₁ : a/3∈Ioo 0 a := by constructor <;> linarith
    have h₂ : (2*a/3)∈Ioo 0 a := by constructor <;> linarith
    have h := mono h₁ h₂ (by linarith)
    rw [eq _ h₁,eq _ h₂] at h
    exact lt_irrefl _ h
  · intro x y px xy ya dx
    have lt := mono ⟨px,xy.trans ya⟩ ⟨px.trans xy,ya⟩ xy
    have neg := neg_of_mul_neg_right dx (rpow_pos_of_pos px α).le
    exact mul_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos (px.trans xy) _).le (by linarith)

theorem no_subquadratic_annular_law (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty T]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) {α:ℝ} (hp:0<α) (ht:α≤2) (γ:ℝ) :
    ¬ shellMinimal (μ.map z) α γ := by
  intro m
  obtain ⟨a,ha⟩ := (isCompact_range zc).exists_isLeast (range_nonempty z)
  obtain ⟨t,htz⟩:=ha.1
  exact no_subquadratic_inner_contact μ zc zp hp ht γ (htz ▸ zp t)
    (fun s=>ha.2 (mem_range_self s)) (htz ▸ shell_contact μ zc zp α γ m t)
end RieszAnnulus
