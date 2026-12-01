module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section

section
namespace RieszAnnulus
open Set Filter Topology
theorem interval_mvt {a b l r : ℝ} (F v : ℝ→ℝ) (Fc:ContinuousOn F (Icc a b))
    (Fv:∀ x∈Ioo a b, HasDerivAt F (v x) x) (hl:a≤l) (h:l<r) (hr:r≤b) :
    ∃ x∈Ioo l r,v x=(F r-F l)/(r-l) :=
  exists_hasDerivAt_eq_slope F v h (Fc.mono (Icc_subset_Icc hl hr))
    (fun x hx=>Fv x (Ioo_subset_Ioo hl hr hx))

theorem pos_of_flux {a b : ℝ} (F v q w D : ℝ→ℝ)
    (Fv : ∀ x∈Ioo a b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo a b, q x=w x*v x) (qD : ∀ x∈Ioo a b, HasDerivAt q (D x) x)
    (nonneg : ∀ x∈Ioo a b,0≤F x) (nonzero : ∃ x∈Ioo a b,D x≠0) : ∃ x∈Ioo a b,0<F x := by
  by_contra! h
  have fzero (x) (hx:x∈Ioo a b) : F x=0 := le_antisymm (h x hx) (nonneg x hx)
  have vzero (x) (hx:x∈Ioo a b) : v x=0 := by
    have eq : F =ᶠ[𝓝 x] fun _=>0 := by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy;exact fzero y hy
    have hz := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq
    exact (Fv x hx).unique hz
  obtain ⟨x,hx,hn⟩:=nonzero
  have eq : q =ᶠ[𝓝 x] fun _=>0 := by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy;rw [qv y hy,vzero y hy,mul_zero]
  exact hn ((qD _ hx).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq))

/-- Two separated zero contacts with zero flux are impossible if the flux derivative
has one interval of positive sign and is nonzero somewhere. -/
theorem no_contact_gap {a b : ℝ} (F v q w D : ℝ→ℝ)
    (Fc:ContinuousOn F (Icc a b)) (qc:ContinuousOn q (Icc a b))
    (Fv : ∀ x∈Ioo a b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo a b, q x=w x*v x) (wp : ∀ x∈Ioo a b,0<w x)
    (qD : ∀ x∈Ioo a b, HasDerivAt q (D x) x)
    (nonneg : ∀ x∈Ioo a b,0≤F x) (Fa:F a=0) (Fb:F b=0) (qa:q a=0) (qb:q b=0)
    (nonzero : ∃ x∈Ioo a b,D x≠0)
    (noDip : ∀ x y z : ℝ,a<x → x<y → y<z → z<b → 0<D x → 0<D z → 0≤D y) : False := by
  obtain ⟨x,hx,hpos⟩:=pos_of_flux F v q w D Fv qv qD nonneg nonzero
  obtain ⟨i,hi,vi⟩:=interval_mvt F v Fc Fv le_rfl hx.1 hx.2.le
  obtain ⟨j,hj,vj⟩:=interval_mvt F v Fc Fv hx.1.le hx.2 le_rfl
  have ij := hi.2.trans hj.1
  have ia : i∈Ioo a b:= ⟨hi.1,hi.2.trans hx.2⟩
  have ja : j∈Ioo a b:= ⟨hx.1.trans hj.1,hj.2⟩
  have pi : 0<q i := by rw [qv i ia,vi,Fa];exact mul_pos (wp i ia) (div_pos (by linarith) (sub_pos.mpr hx.1))
  have nj : q j<0 := by rw [qv j ja,vj,Fb];exact mul_neg_of_pos_of_neg (wp j ja) (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.2))
  obtain ⟨u,hu,du⟩:=interval_mvt q D qc qD le_rfl ia.1 ia.2.le
  obtain ⟨t,ht,dt⟩:=interval_mvt q D qc qD ia.1.le ij ja.2.le
  obtain ⟨z,hz,dz⟩:=interval_mvt q D qc qD ja.1.le ja.2 le_rfl
  have pu : 0<D u := by rw [du,qa];exact div_pos (by linarith) (sub_pos.mpr ia.1)
  have pz : 0<D z := by rw [dz,qb];exact div_pos (by linarith) (sub_pos.mpr ja.2)
  have nt : D t<0 := by rw [dt];exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ij)
  exact (not_le_of_gt nt) (noDip u t z hu.1 (hu.2.trans ht.1) (ht.2.trans hz.1) hz.2 pu pz)

/-- A gap from zero to the first positive contact is likewise impossible when positive
flux derivative cannot occur after a point of negative flux derivative. -/
theorem no_initial_gap {a b : ℝ} (F v q w D : ℝ→ℝ)
    (Fc:ContinuousOn F (Icc a b)) (qc:ContinuousOn q (Icc a b))
    (Fv : ∀ x∈Ioo a b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo a b, q x=w x*v x) (wp : ∀ x∈Ioo a b,0<w x)
    (qD : ∀ x∈Ioo a b, HasDerivAt q (D x) x)
    (nonneg : ∀ x∈Ioo a b,0≤F x) (Fb:F b=0) (qa:q a=0) (qb:q b=0)
    (nonzero : ∃ x∈Ioo a b,D x≠0)
    (noRise : ∀ y z : ℝ,a<y → y<z → z<b → D y<0 → D z≤0) : False := by
  obtain ⟨x,hx,hpos⟩:=pos_of_flux F v q w D Fv qv qD nonneg nonzero
  obtain ⟨j,hj,vj⟩:=interval_mvt F v Fc Fv hx.1.le hx.2 le_rfl
  have ja : j∈Ioo a b:= ⟨hx.1.trans hj.1,hj.2⟩
  have nj : q j<0 := by rw [qv j ja,vj,Fb];exact mul_neg_of_pos_of_neg (wp j ja) (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.2))
  obtain ⟨y,hy,dy⟩:=interval_mvt q D qc qD le_rfl ja.1 ja.2.le
  obtain ⟨z,hz,dz⟩:=interval_mvt q D qc qD ja.1.le ja.2 le_rfl
  have ny : D y<0 := by rw [dy,qa];exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ja.1)
  have pz : 0<D z := by rw [dz,qb];exact div_pos (by linarith) (sub_pos.mpr ja.2)
  exact (not_le_of_gt pz) (noRise y z hy.1 (hy.2.trans hz.1) hz.2 ny)

theorem no_origin_contact {b : ℝ} (F v q w D : ℝ→ℝ)
    (Fc:ContinuousOn F (Icc 0 b)) (qc:ContinuousOn q (Icc 0 b))
    (Fv : ∀ x∈Ioo 0 b, HasDerivAt F (v x) x)
    (qv : ∀ x∈Ioo 0 b, q x=w x*v x) (wp : ∀ x∈Ioo 0 b,0<w x)
    (qD : ∀ x∈Ioo 0 b, HasDerivAt q (D x) x) (qa:q 0=0)
    (Dneg:∀ x∈Ioo 0 b,D x<0) : StrictAntiOn F (Icc 0 b) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,vi⟩:=interval_mvt F v Fc Fv hx.1 hxy hy.2
  have ia : i∈Ioo 0 b := ⟨hx.1.trans_lt hi.1,hi.2.trans_le hy.2⟩
  obtain ⟨j,hj,dj⟩:=interval_mvt q D qc qD le_rfl ia.1 ia.2.le
  have n:=Dneg j ⟨hj.1,hj.2.trans ia.2⟩
  rw [dj,qa,sub_zero] at n
  have ni : q i<0 := by apply lt_of_not_ge;intro hw;exact (not_le_of_gt n) (div_nonneg hw (sub_pos.mpr ia.1).le)
  rw [qv i ia] at ni
  have neg:=neg_of_mul_neg_right ni (wp i ia).le
  rw [vi] at neg
  apply lt_of_not_ge;intro hh
  exact (not_le_of_gt neg) (div_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr hxy).le)
end RieszAnnulus
end

section
namespace RieszAnnulus
open Real Set MeasureTheory
/-- Spherical average of the reciprocal squared distance between radii r and z, in
three dimensions. The polar height t=cos θ has normalized area element dt/2. -/
def shellAverage (r z : ℝ) : ℝ :=
  (∫ t in (-1:ℝ)..1, 1/(r^2+z^2-2*r*z*t))/2

theorem shellAverage_symm (r z : ℝ) : shellAverage r z=shellAverage z r := by
  unfold shellAverage
  congr 2
  funext t
  ring_nf

theorem shellAverage_zero {r:ℝ} (hr:r≠0) : shellAverage r 0=1/r^2 := by
  simp [shellAverage];ring

theorem shellAverage_log {r z : ℝ} (hz : 0<z) (hzr:z<r) :
    shellAverage r z=(log (r+z)-log (r-z))/(2*r*z) := by
  have hr := hz.trans hzr
  have hp : 0<2*r*z := by positivity
  let u := fun t : ℝ => r^2+z^2-2*r*z*t
  have up (t) (ht:t∈uIcc (-1:ℝ) 1) : 0<u t := by
    rw [uIcc_of_le (by norm_num)] at ht
    dsimp [u]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hzr),mul_nonneg hp.le (sub_nonneg.mpr ht.2)]
  have der (t) (ht:t∈uIcc (-1:ℝ) 1) :
      HasDerivAt (fun w=>log (u w)/(-(2*r*z))) (1/u t) t := by
    have hd : HasDerivAt u (-(2*r*z)) t := by
      convert (hasDerivAt_const t (r^2+z^2)).sub ((hasDerivAt_id t).const_mul (2*r*z)) using 1 <;> first | rfl | ring
    convert (hd.log (up _ ht).ne').div_const (-(2*r*z)) using 1 <;> field_simp <;> ring
  have cint : ContinuousOn (fun t=>1/u t) (uIcc (-1:ℝ) 1) :=
    continuousOn_const.div (by dsimp [u];fun_prop) (fun t ht=>(up t ht).ne')
  have it := intervalIntegral.integral_eq_sub_of_hasDerivAt der cint.intervalIntegrable
  change (∫ t in (-1:ℝ)..1, 1/u t)/2=_
  rw [it,show u 1=(r-z)^2 by dsimp [u];ring,show u (-1)=(r+z)^2 by dsimp [u];ring,
    log_pow,log_pow]
  field_simp
  ring

/-- The exact positive angular expansion on either side of a charge shell, specialized
to p=2 and d=3 (the logarithmic Riesz equilibrium problem). -/
theorem hasSum_shellAverage {r z : ℝ} (hz : 0<z) (hzr:z<r) :
    HasSum (fun j : ℕ => (z/r)^(2*j)/(r^2*(2*(j:ℝ)+1))) (shellAverage r z) := by
  have hr := hz.trans hzr
  have hq : |z/r|<1 := by rw [abs_of_pos (div_pos hz hr)];exact (div_lt_one hr).2 hzr
  have h := (hasSum_log_sub_log_of_abs_lt_one hq).mul_left (1/(2*r*z))
  have hplus : 1+z/r=(r+z)/r := by field_simp
  have hminus : 1-z/r=(r-z)/r := by field_simp
  rw [hplus,hminus,log_div (by positivity) hr.ne',log_div (sub_pos.mpr hzr).ne' hr.ne'] at h
  convert h using 1
  · funext j
    rw [show (z/r)^(2*j+1)=(z/r)^(2*j)*(z/r) from pow_succ ..]
    generalize (z/r)^(2*j)=P
    field_simp [hr.ne',hz.ne']
    <;> ring
  · rw [shellAverage_log hz hzr]
    ring
end RieszAnnulus
end

section
namespace RieszAnnulus
open Set Real MeasureTheory

/-- Integrating convex functions preserves convexity. Strict convexity on a
positive-measure set of sources makes the integrated function strictly convex. -/
theorem strictConvexOn_integral {T : Type*} [MeasurableSpace T] (μ : Measure T)
    {I : Set ℝ} (cv : Convex ℝ I) (f : T→ℝ→ℝ)
    (fi : ∀ x∈I, Integrable (fun t=>f t x) μ)
    (fv : ∀ t, ConvexOn ℝ I (f t))
    (strictMass : 0<μ {t | StrictConvexOn ℝ I (f t)}) :
    StrictConvexOn ℝ I (fun x=>∫ t,f t x ∂μ) := by
  refine ⟨cv,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let m := a • x + b • y
  have hm : m∈I := cv hx hy ha.le hb.le hab
  let g := fun t => a * f t x+b * f t y-f t m
  have nn : 0≤g := fun t => sub_nonneg.mpr ((fv t).2 hx hy ha.le hb.le hab)
  have gi : Integrable g μ := ((fi x hx).const_mul a |>.add ((fi y hy).const_mul b)).sub (fi m hm)
  have sup : {t | StrictConvexOn ℝ I (f t)} ⊆ Function.support g := by
    intro t ht
    exact (sub_pos.mpr (ht.2 hx hy hxy ha hb hab)).ne'
  have pos := (integral_pos_iff_support_of_nonneg nn gi).2 (strictMass.trans_le (measure_mono sup))
  dsimp only [g] at pos
  rw [integral_sub (f:=fun t=>a*f t x+b*f t y) (g:=fun t=>f t m) ((fi x hx).const_mul a |>.add ((fi y hy).const_mul b)) (fi m hm),
    integral_add ((fi x hx).const_mul a) ((fi y hy).const_mul b),integral_const_mul,integral_const_mul] at pos
  exact sub_pos.mp pos

theorem strictConvexOn_exp_slope {I : Set ℝ} (cv : Convex ℝ I) {k : ℝ} (hk:k≠0) :
    StrictConvexOn ℝ I (fun u=>exp (k*u)) := by
  refine ⟨cv,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := strictConvexOn_exp.2 (mem_univ (k*x)) (mem_univ (k*y))
    (fun he => hxy (mul_left_cancel₀ hk he)) ha hb hab
  simpa only [smul_eq_mul, mul_add, mul_left_comm k] using h

theorem convexOn_exp_slope {I : Set ℝ} (cv : Convex ℝ I) (k : ℝ) :
    ConvexOn ℝ I (fun u=>exp (k*u)) := by
  by_cases hk:k=0
  · simpa [hk] using (convexOn_const (1:ℝ) cv)
  exact (strictConvexOn_exp_slope cv hk).convexOn

theorem strictConvexOn_mellin {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (k : T→ℝ) {I : Set ℝ} (cv:Convex ℝ I)
    (fi : ∀ u∈I,Integrable (fun t=>exp (k t*u)) μ)
    (mass : 0<μ {t | k t≠0}) :
    StrictConvexOn ℝ I (fun u=>∫ t,exp (k t*u) ∂μ) :=
  strictConvexOn_integral μ cv _ fi (fun t=>convexOn_exp_slope cv (k t))
    (mass.trans_le (measure_mono (fun t ht=>strictConvexOn_exp_slope cv ht)))

theorem strictConvexOn_not_constant {a b : ℝ} (hab:a<b) {f:ℝ→ℝ}
    (cv:StrictConvexOn ℝ (Ioo a b) f) (c:ℝ) : ∃ x∈Ioo a b, f x≠c := by
  by_contra! h
  let x := (2*a+b)/3
  let y := (a+2*b)/3
  have hx : x∈Ioo a b := by constructor <;> dsimp [x] <;> linarith
  have hy : y∈Ioo a b := by constructor <;> dsimp [y] <;> linarith
  have hn : x≠y := by dsimp [x,y];linarith
  have s := cv.2 hx hy hn (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  rw [h x hx,h y hy,h _ (cv.1 hx hy (by norm_num) (by norm_num) (by norm_num))] at s
  simp only [smul_eq_mul] at s
  linarith

/-- The source-free radial comparison only uses strict convexity of the normalized
Riesz term in log radius, the radial flux identity, and the two Euler contacts. -/
theorem no_gap_of_convex_pressure {a b A : ℝ} (ha:0<a) (hab:a<b) (F v q w c P : ℝ→ℝ)
    (cv:StrictConvexOn ℝ (Ioo (log a) (log b)) P)
    (Fc:ContinuousOn F (Icc a b)) (qc:ContinuousOn q (Icc a b))
    (Fv:∀ r∈Ioo a b, HasDerivAt F (v r) r)
    (qv:∀ r∈Ioo a b,q r=w r*v r) (wp:∀ r∈Ioo a b,0<w r) (cp:∀ r∈Ioo a b,0<c r)
    (qD:∀ r∈Ioo a b, HasDerivAt q (c r*(A-P (log r))) r)
    (nonneg:∀ r∈Ioo a b,0≤F r) (Fa:F a=0) (Fb:F b=0) (qa:q a=0) (qb:q b=0) : False := by
  have lh (r) (hr:r∈Ioo a b) : log r∈Ioo (log a) (log b) :=
    ⟨log_lt_log ha hr.1,log_lt_log (ha.trans hr.1) hr.2⟩
  apply no_contact_gap F v q w _ Fc qc Fv qv wp qD nonneg Fa Fb qa qb
  · obtain ⟨u,hu,hn⟩:=strictConvexOn_not_constant (log_lt_log ha hab) cv A
    have he : exp u∈Ioo a b := by
      constructor
      · simpa [exp_log ha] using exp_lt_exp.mpr hu.1
      · simpa [exp_log (ha.trans hab)] using exp_lt_exp.mpr hu.2
    refine ⟨exp u,he,?_⟩
    exact mul_ne_zero (cp _ he).ne' (by simpa only [log_exp] using sub_ne_zero.mpr hn.symm)
  · intro x y z ax xy yz zb px pz
    have hx : x∈Ioo a b := ⟨ax,xy.trans (yz.trans zb)⟩
    have hz : z∈Ioo a b := ⟨ax.trans (xy.trans yz),zb⟩
    have py := cv.convexOn.le_max_of_mem_Icc (lh x hx) (lh z hz)
      (show log y∈Icc (log x) (log z) from
        ⟨(log_lt_log (ha.trans ax) xy).le,(log_lt_log (ha.trans (ax.trans xy)) yz).le⟩)
    have p₁ := pos_of_mul_pos_right px (cp x hx).le
    have p₂ := pos_of_mul_pos_right pz (cp z hz).le
    exact mul_nonneg (cp y ⟨ax.trans xy,yz.trans zb⟩).le
      (sub_nonneg.mpr (py.trans (max_le (sub_pos.mp p₁).le (sub_pos.mp p₂).le)))
end RieszAnnulus
end

section
namespace RieszAnnulus
open Set Real MeasureTheory

theorem strictConvexOn_sum_exp {I : Set ℝ} (cv : Convex ℝ I)
    (c k : ℕ→ℝ) (f : ℝ→ℝ) (cp:∀ j,0<c j) (kn:∃ j,k j≠0)
    (series:∀ u∈I,HasSum (fun j=>c j*exp (k j*u)) (f u)) :
    StrictConvexOn ℝ I f := by
  refine ⟨cv,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let m := a • x+b • y
  have hm : m∈I := cv hx hy ha.le hb.le hab
  let term := fun j u=>c j*exp (k j*u)
  have hs : HasSum (fun j=>a*term j x+b*term j y) (a*f x+b*f y) :=
    ((series x hx).mul_left a).add ((series y hy).mul_left b)
  have leq (j) : term j m≤a*term j x+b*term j y := by
    have h := (convexOn_exp_slope cv (k j)).2 hx hy ha.le hb.le hab
    dsimp only [term,m]
    calc
      _ ≤ c j * (a * exp (k j*x)+b*exp (k j*y)) := mul_le_mul_of_nonneg_left h (cp j).le
      _ = _ := by ring
  obtain ⟨j,hj⟩:=kn
  have ltq : term j m<a*term j x+b*term j y := by
    have h := (strictConvexOn_exp_slope cv hj).2 hx hy hxy ha hb hab
    dsimp only [term,m]
    calc
      _ < c j * (a * exp (k j*x)+b*exp (k j*y)) := mul_lt_mul_of_pos_left h (cp j)
      _ = _ := by ring
  have lt := (series m hm).summable.tsum_lt_tsum leq ltq hs.summable
  rwa [(series m hm).tsum_eq,hs.tsum_eq] at lt

/-- The normalized reciprocal-square pressure at logarithmic radius u. Here h is
the log radius of the source shell and c is the external radial scaling exponent. -/
def logShell (c h u : ℝ) := exp (c*u)*shellAverage (exp u) (exp h)

theorem interior_series (c h u : ℝ) (hu:h<u) :
    HasSum (fun j : ℕ=> (exp ((2*j)*h)/(2*(j:ℝ)+1))*exp ((c-2-2*j)*u)) (logShell c h u) := by
  have hs := (hasSum_shellAverage (exp_pos h) (exp_lt_exp.mpr hu)).mul_left (exp (c*u))
  refine hs.congr_fun (fun j=>?_ )
  rw [← exp_sub,← exp_nat_mul,← exp_nat_mul]
  push_cast
  field_simp
  repeat rw [←exp_add]
  congr 1
  ring

theorem exterior_series (c h u : ℝ) (hu:u<h) :
    HasSum (fun j : ℕ=> (exp ((-2-2*j)*h)/(2*(j:ℝ)+1))*exp ((c+2*j)*u)) (logShell c h u) := by
  have hs := (hasSum_shellAverage (exp_pos u) (exp_lt_exp.mpr hu)).mul_left (exp (c*u))
  unfold logShell
  rw [shellAverage_symm (exp u)]
  refine hs.congr_fun (fun j=>?_ )
  rw [← exp_sub,← exp_nat_mul,← exp_nat_mul]
  push_cast
  field_simp
  repeat rw [←exp_add]
  congr 1
  ring

theorem strictConvexOn_logShell {a b : ℝ} (c h : ℝ) (gap:h≤a ∨ b≤h) :
    StrictConvexOn ℝ (Ioo a b) (logShell c h) := by
  rcases gap with ha|hb
  · apply strictConvexOn_sum_exp (convex_Ioo a b) (fun j=>(exp ((2*j)*h)/(2*(j:ℝ)+1)))
      (fun j=>c-2-2*j) _ (fun j=>by positivity) _ (fun u hu=>interior_series c h u (ha.trans_lt hu.1))
    by_cases k:c-2=0
    · exact ⟨1,by norm_num;linarith⟩
    · exact ⟨0,by simpa using k⟩
  · apply strictConvexOn_sum_exp (convex_Ioo a b) (fun j=>exp ((-2-2*j)*h)/(2*(j:ℝ)+1))
      (fun j=>c+2*j) _ (fun j=>by positivity) _ (fun u hu=>exterior_series c h u (hu.2.trans_le hb))
    by_cases k:c=0
    · exact ⟨1,by simp [k]⟩
    · exact ⟨0,by simpa using k⟩

end RieszAnnulus
end

section
namespace RieszAnnulus
open Real Filter MeasureTheory Set Topology

-- Keep the numeral witness from the original module when declarations share this file.
theorem logPrimitive._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

def logPrimitive (x:ℝ) := x^2*log x-x^2/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast logPrimitive._proof_1))

def primitiveSlope (x:ℝ) := 2*(x*log x)

@[fun_prop] theorem primitiveSlope_continuous : Continuous primitiveSlope :=
  continuous_const.mul continuous_mul_log

theorem logPrimitive_deriv (x:ℝ) : HasDerivAt logPrimitive (primitiveSlope x) x := by
  by_cases hx:x=0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have lim : Tendsto (fun x:ℝ=>x*log x-x/2) (𝓝 0) (𝓝 (primitiveSlope 0)) := by
      have h : Continuous (fun x : ℝ=>x*log x-x/2) := continuous_mul_log.sub (continuous_id.div_const 2)
      simpa [primitiveSlope] using h.continuousAt (x:=0) |>.tendsto
    apply (lim.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x≠0 at hx
    simp [slope_def_field,logPrimitive]
    field_simp
  convert (((hasDerivAt_id x).pow 2).mul (hasDerivAt_log hx)).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
  · rfl
  · simp [primitiveSlope];field_simp;ring

theorem primitiveSlope_deriv {x:ℝ} (hx:x≠0) : HasDerivAt primitiveSlope (2*(log x+1)) x :=
  (hasDerivAt_mul_log hx).const_mul 2

def radialNumerator (z r:ℝ) := -(logPrimitive (r+z)-logPrimitive (r-z))/(4*z)

def radialNumeratorSlope (z r:ℝ) := -(primitiveSlope (r+z)-primitiveSlope (r-z))/(4*z)

/-- The logarithmic pair energy of two concentric spherical shells in three dimensions. -/
def logKernel (r z : ℝ) := radialNumerator z r/r

theorem logKernel_polar_integral {r z : ℝ} (hr:0<r) (hz:0<z) :
    logKernel r z = -(∫ t in (-1:ℝ)..1, log (r^2+z^2-2*r*z*t))/4 := by
  rw [intervalIntegral.integral_comp_sub_mul log (show 2*r*z≠0 by positivity),
    integral_log]
  rw [show r^2+z^2-2*r*z*(-1)=(r+z)^2 by ring,
    show r^2+z^2-2*r*z*1=(r-z)^2 by ring,log_pow,log_pow]
  simp only [smul_eq_mul]
  unfold logKernel radialNumerator logPrimitive
  field_simp
  ring

theorem logKernel_symm {r z:ℝ} (hr:0<r) (hz:0<z) : logKernel r z=logKernel z r := by
  rw [logKernel_polar_integral hr hz,logKernel_polar_integral hz hr]
  congr 3
  funext t
  ring_nf

theorem radialNumerator_deriv (z r:ℝ) :
    HasDerivAt (radialNumerator z) (radialNumeratorSlope z r) r := by
  let hp := (logPrimitive_deriv (r+z)).comp r ((hasDerivAt_id r).add_const z)
  let hm := (logPrimitive_deriv (r-z)).comp r ((hasDerivAt_id r).sub_const z)
  convert (hp.sub hm).neg.div_const (4*z) using 1
  · rfl
  · simp [radialNumeratorSlope]

theorem radialNumeratorSlope_deriv {z r:ℝ} (hz:0<z) (hr:0<r) (hne:r≠z) :
    HasDerivAt (radialNumeratorSlope z) (-(log (r+z)-log (r-z))/(2*z)) r := by
  let hp := (primitiveSlope_deriv (show r+z≠0 by positivity)).comp r ((hasDerivAt_id r).add_const z)
  let hm := (primitiveSlope_deriv (sub_ne_zero.mpr hne)).comp r ((hasDerivAt_id r).sub_const z)
  convert (hp.sub hm).neg.div_const (4*z) using 1
  · rfl
  · simp;field_simp;ring

def shellFlux (z r:ℝ) := r*radialNumeratorSlope z r-radialNumerator z r

theorem logKernel_deriv {r : ℝ} (hr:r≠0) (z:ℝ) :
    HasDerivAt (fun r=>logKernel r z) (shellFlux z r/r^2) r := by
  convert (radialNumerator_deriv z r).div (hasDerivAt_id r) hr using 1
  · rfl
  · simp [shellFlux];ring

theorem shellFlux_continuous (z:ℝ) : Continuous (shellFlux z) := by
  unfold shellFlux radialNumeratorSlope
  have hc : Continuous (radialNumerator z) := continuous_iff_continuousAt.mpr (fun r=>(radialNumerator_deriv z r).continuousAt)
  fun_prop (disch:=exact primitiveSlope_continuous)

theorem shellFlux_deriv {r z : ℝ} (hr:0<r) (hz:0<z) (hne:r≠z) :
    HasDerivAt (shellFlux z) (-(r^2)*shellAverage r z) r := by
  have h : shellAverage r z=(log (r+z)-log (r-z))/(2*r*z) := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [shellAverage_symm,shellAverage_log hr h,add_comm r z,
        show r-z=-(z-r) by ring,log_neg_eq_log];ring
    · exact shellAverage_log hz h
  convert ((hasDerivAt_id r).mul (radialNumeratorSlope_deriv hz hr hne)).sub (radialNumerator_deriv z r) using 1
  · rfl
  · rw [h];simp;field_simp;ring

end RieszAnnulus
end

section
namespace RieszAnnulus
open Filter Set MeasureTheory Topology
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T]
  [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
theorem compact_integrable (μ : Measure T) [IsFiniteMeasure μ] {f : T→ℝ} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem compact_integral_continuous (μ : Measure T) [IsFiniteMeasure μ]
    (f : ℝ→T→ℝ) (h : Continuous f.uncurry) : Continuous (fun x=>∫ t,f x t ∂μ) := by
  simpa using continuous_parametric_integral_of_continuous (μ:=μ) h isCompact_univ

theorem compact_integral_deriv (μ : Measure T) [IsFiniteMeasure μ]
    (f g : ℝ→T→ℝ) {K : Set ℝ} {x : ℝ} (Kc : IsCompact K) (Kn : K∈𝓝 x)
    (fc : ContinuousOn f.uncurry (K ×ˢ univ)) (gc : ContinuousOn g.uncurry (K ×ˢ univ))
    (diff : ∀ t r,r∈K→HasDerivAt (fun u=>f u t) (g r t) r) :
    HasDerivAt (fun u=>∫ t,f u t ∂μ) (∫ t,g x t ∂μ) x := by
  have hc {φ : ℝ→T→ℝ} (h : ContinuousOn φ.uncurry (K ×ˢ univ)) {r} (hr:r∈K) : Continuous (φ r) :=
    h.comp_continuous (show Continuous (fun t : T=>(r,t)) by fun_prop) (fun t=>⟨hr,mem_univ t⟩)
  obtain ⟨C,hC⟩ := (Kc.prod (isCompact_univ (X:=T))).exists_bound_of_continuousOn gc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) Kn
    (by filter_upwards [Kn] with r hr;exact (hc fc hr).aestronglyMeasurable) (compact_integrable μ (hc fc (mem_of_mem_nhds Kn)))
    (hc gc (mem_of_mem_nhds Kn)).aestronglyMeasurable
    (ae_of_all _ (fun t r hr=>hC (r,t) ⟨hr,mem_univ t⟩)) (integrable_const C)
    (ae_of_all _ diff)).2
end RieszAnnulus
end

section
namespace RieszVariation
open MeasureTheory Set Filter Topology
open scoped ENNReal

def mean (K:ℝ→ℝ→ℝ) (ν:Measure ℝ) (x:ℝ) := ∫ y,K x y ∂ν

def field (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) (x:ℝ) := V x+mean K ν x

-- Keep the numeral witness from the original module when declarations share this file.
theorem energy._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

def energy (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) :=
  (∫ x, mean K ν x ∂ν) + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast energy._proof_1))*∫ x,V x ∂ν

def mix (ν:Measure ℝ) (r θ:ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-θ) • ν + ENNReal.ofReal θ • Measure.dirac r

def shellMinimal (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) (A:Set ℝ) :=
  ∀ r∈A,∀ θ∈Icc (0:ℝ) 1,energy K V ν≤energy K V (mix ν r θ)

structure FiniteEnergy (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) : Prop where
  measurable_kernel : Measurable K.uncurry
  symmetric_kernel : ∀ x y,K x y=K y x
  integrable_section : ∀ x,Integrable (K x) ν
  integrable_mean : Integrable (mean K ν) ν
  integrable_field : Integrable V ν

theorem integral_mix (ν:Measure ℝ) (r:ℝ) {θ:ℝ} (hθ:θ∈Icc 0 1) {f:ℝ→ℝ} (fi:Integrable f ν) :
    (∫ x,f x ∂mix ν r θ)=(1-θ)*(∫ x,f x ∂ν)+θ*f r := by
  rw [mix,integral_add_measure (fi.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (show ‖f r‖ₑ<∞ from enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac]
  simp [ENNReal.toReal_ofReal hθ.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2)]

theorem energy_mix {K:ℝ→ℝ→ℝ} {V:ℝ→ℝ} {ν:Measure ℝ} (H:FiniteEnergy K V ν)
    (r:ℝ) {θ:ℝ} (hθ:θ∈Icc 0 1) :
    energy K V (mix ν r θ) =
      (1-θ)^2*(∫ x,mean K ν x ∂ν)+2*θ*(1-θ)*mean K ν r+θ^2*K r r+
        2*((1-θ)*(∫ x,V x ∂ν)+θ*V r) := by
  let L := fun x=>(1-θ)*mean K ν x+θ*K r x
  have hi := (H.integrable_mean.const_mul (1-θ)).add ((H.integrable_section r).const_mul θ)
  have inner (x) : mean K (mix ν r θ) x=L x := by
    rw [mean,integral_mix ν r hθ (H.integrable_section x),H.symmetric_kernel x r]
    rfl
  have iL : (∫ x,L x ∂ν)=(1-θ)*(∫ x,mean K ν x ∂ν)+θ*mean K ν r := by
    dsimp only [L]
    rw [integral_add (H.integrable_mean.const_mul _) ((H.integrable_section r).const_mul _),
      integral_const_mul,integral_const_mul]
    rfl
  unfold energy
  simp_rw [inner]
  rw [integral_mix ν r hθ (f:=L) hi,iL,integral_mix ν r hθ H.integrable_field]
  dsimp only [L]
  ring

def level (K:ℝ→ℝ→ℝ) (V:ℝ→ℝ) (ν:Measure ℝ) :=
  (∫ x,mean K ν x ∂ν)+(∫ x,V x ∂ν)

/-- A global lower bound for the Euler potential, deduced by testing true energy
with one added point mass. -/
theorem euler_lower {K:ℝ→ℝ→ℝ} {V:ℝ→ℝ} {ν:Measure ℝ} {A:Set ℝ}
    (H:FiniteEnergy K V ν) (m:shellMinimal K V ν A) {r:ℝ} (hr:r∈A) :
    level K V ν≤field K V ν r := by
  let c:=2*(field K V ν r-level K V ν)
  let v:=(∫ x,mean K ν x ∂ν)-2*mean K ν r+K r r
  have nn : ∀ᶠ θ:ℝ in 𝓝[>] 0,0≤c+θ*v := by
    have h1 : Iio (1:ℝ)∈𝓝[>] 0 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin,h1] with θ hθ hθ'
    have hp : 0<θ := hθ
    have hh : θ∈Icc (0:ℝ) 1 := ⟨hp.le,(show θ<1 from hθ').le⟩
    have cmp := m r hr θ hh
    rw [energy_mix H r hh] at cmp
    have pol : θ*(c+θ*v)=
      ((1-θ)^2*(∫ x,mean K ν x ∂ν)+2*θ*(1-θ)*mean K ν r+θ^2*K r r+
        2*((1-θ)*(∫ x,V x ∂ν)+θ*V r))-energy K V ν := by
      dsimp only [c,v,field,level,energy];ring
    apply nonneg_of_mul_nonneg_right (a:=θ) _ hp
    rw [pol];exact sub_nonneg.mpr cmp
  have hc : Continuous (fun θ:ℝ=>c+θ*v) := by fun_prop
  have lim : Tendsto (fun θ:ℝ=>c+θ*v) (𝓝[>] 0) (𝓝 c) := by
    simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have pos := ge_of_tendsto lim nn
  dsimp only [c] at pos
  linarith

/-- The Euler potential of a probability law equals the same level almost everywhere. -/
theorem euler_contact {K:ℝ→ℝ→ℝ} {V:ℝ→ℝ} {ν:Measure ℝ} [IsProbabilityMeasure ν] {A:Set ℝ}
    (H:FiniteEnergy K V ν) (m:shellMinimal K V ν A) (supp:∀ᵐ r∂ν,r∈A) :
    ∀ᵐ r∂ν,field K V ν r=level K V ν := by
  let f:=fun r=>field K V ν r-level K V ν
  have fi : Integrable f ν := (H.integrable_field.add H.integrable_mean).sub (integrable_const _)
  have nn : 0≤ᵐ[ν] f := supp.mono (fun r hr=>sub_nonneg.mpr (euler_lower H m hr))
  have eq : (∫ r,f r ∂ν)=0 := by
    dsimp only [f,field]
    rw [integral_sub (f:=fun r=>V r+mean K ν r) (H.integrable_field.add H.integrable_mean) (integrable_const _),
      integral_add H.integrable_field H.integrable_mean]
    simp [level,add_comm]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn fi).mp eq] with r hr
  exact sub_eq_zero.mp hr
end RieszVariation
end

section
namespace RieszAnnulus
open Set MeasureTheory Filter Topology

/-- The same Borel radius law, regarded as a probability on its topological support. -/
def supportLaw (ν : Measure ℝ) : Measure ν.support := ν.comap ((↑) : ν.support→ℝ)

theorem supportLaw_map (ν:Measure ℝ) :
    (supportLaw ν).map ((↑) : ν.support→ℝ)=ν := by
  rw [supportLaw,map_comap_subtype_coe (Measure.isClosed_support (μ:=ν)).measurableSet ν]
  exact Measure.restrict_eq_self_of_ae_mem (Measure.support_mem_ae (μ:=ν))

instance supportLaw_probability (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (supportLaw ν) :=
  (Measure.isProbabilityMeasure_map_iff (μ:=supportLaw ν) measurable_subtype_coe.aemeasurable).mp
    (by rw [supportLaw_map];infer_instance)

instance supportLaw_openPos (ν:Measure ℝ) : (supportLaw ν).IsOpenPosMeasure := by
  constructor
  intro U hu hne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨p,hp⟩ := hne
  have hv := (Measure.mem_support_iff_forall (μ:=ν) p.val).mp p.property V (hV.mem_nhds hp)
  have hv' := hv.ne'
  rw [←supportLaw_map ν,Measure.map_apply measurable_subtype_coe hV.measurableSet] at hv'
  exact hv'

end RieszAnnulus
end

section
namespace RieszAnnulus
open Set Filter Real MeasureTheory Topology
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

/-- The Euler potential of a radial logarithmic interaction in dimension three with
external field γr^α. z gives the positive source-shell radii. -/
def logField (μ : Measure T) (z : T→ℝ) (α γ r : ℝ) :=
  γ*r^α + ∫ t,logKernel r (z t) ∂μ

def logFlux (μ : Measure T) (z : T→ℝ) (α γ r : ℝ) :=
  γ*α*r^(α+1) + ∫ t,shellFlux (z t) r ∂μ

@[fun_prop] theorem logPrimitive_continuous : Continuous logPrimitive :=
  continuous_iff_continuousAt.mpr (fun x=>(logPrimitive_deriv x).continuousAt)

theorem numerator_joint {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) :
    Continuous (fun p:ℝ×T=>radialNumerator (z p.2) p.1) := by
  unfold radialNumerator
  have hn : ∀ p : ℝ×T,4*z p.2≠0 := fun p=>mul_ne_zero (by norm_num) (zp _).ne'
  fun_prop (disch:=assumption)

theorem flux_joint {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) :
    Continuous (fun p:ℝ×T=>shellFlux (z p.2) p.1) := by
  have n := numerator_joint zc zp
  unfold shellFlux radialNumeratorSlope
  have hn : ∀ p : ℝ×T,4*z p.2≠0 := fun p=>mul_ne_zero (by norm_num) (zp _).ne'
  fun_prop (disch:=assumption)

theorem logField_deriv (μ : Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) (α γ : ℝ) {r:ℝ} (hr:0<r) :
    HasDerivAt (logField μ z α γ) (logFlux μ z α γ r/r^2) r := by
  let K := Icc (r/2) (r+1)
  have hh (p : ℝ×T) (hp : p∈K ×ˢ univ) : p.1≠0 := by have a:=hp.1.1;linarith
  have fc : ContinuousOn (fun p:ℝ×T=>logKernel p.1 (z p.2)) (K ×ˢ univ) :=
    (numerator_joint zc zp).continuousOn.div continuous_fst.continuousOn hh
  have gc : ContinuousOn (fun p:ℝ×T=>shellFlux (z p.2) p.1/p.1^2) (K ×ˢ univ) :=
    (flux_joint zc zp).continuousOn.div ((continuous_fst.pow 2).continuousOn) (fun p hp=>pow_ne_zero 2 (hh p hp))
  have di := compact_integral_deriv μ (fun x t=>logKernel x (z t)) (fun x t=>shellFlux (z t) x/x^2)
    (K:=K) (x:=r) isCompact_Icc (Icc_mem_nhds (by linarith) (by linarith))
    fc gc (fun t x hx=>logKernel_deriv (hh (x,t) ⟨hx,mem_univ t⟩) _)
  have poweq : r^(α+1) = r^(α-1)*r^2 := by
    rw [←Real.rpow_natCast r 2,←Real.rpow_add hr];congr 1;ring
  convert ((hasDerivAt_rpow_const (x:=r) (p:=α) (Or.inl hr.ne')).const_mul γ).add di using 1
  · rfl
  · rw [integral_div,logFlux,poweq];field_simp

theorem logFlux_continuousOn (μ : Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) (α γ:ℝ) : ContinuousOn (logFlux μ z α γ) (Ioi 0) := by
  have h := compact_integral_continuous μ (fun r t=>shellFlux (z t) r) (flux_joint zc zp)
  exact ((continuousOn_const.mul (continuousOn_id.rpow_const (by intro r hr;exact Or.inl (ne_of_gt hr)))).add h.continuousOn)

theorem shellAverage_closed {r z : ℝ} (hr:0<r) (hz:0<z) (hn:r≠z) :
    shellAverage r z=(log (r+z)-log (r-z))/(2*r*z) := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [shellAverage_symm,shellAverage_log hr h,add_comm r z,show r-z=-(z-r) by ring,log_neg_eq_log]
    ring
  · exact shellAverage_log hz h

theorem pressure_joint {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) {K : Set ℝ}
    (kp:∀ r∈K,0<r) (apart:∀ r∈K,∀ t,r≠z t) :
    ContinuousOn (fun p:ℝ×T=>shellAverage p.1 (z p.2)) (K ×ˢ univ) := by
  have z₂ : Continuous (fun p:ℝ×T=>z p.2) := zc.comp continuous_snd
  apply ContinuousOn.congr (f:=(fun p:ℝ×T=>(log (p.1+z p.2)-log (p.1-z p.2))/(2*p.1*z p.2)))
  · apply ContinuousOn.div
    · exact ((continuous_fst.add z₂).continuousOn.log (fun p hp=>(add_pos (kp _ hp.1) (zp _)).ne')).sub
        ((continuous_fst.sub z₂).continuousOn.log (fun p hp=>sub_ne_zero.mpr (apart _ hp.1 _)))
    · fun_prop
    · intro p hp;exact mul_ne_zero (mul_ne_zero two_ne_zero (kp _ hp.1).ne') (zp _).ne'
  · intro p hp
    exact shellAverage_closed (kp _ hp.1) (zp _) (apart _ hp.1 _)

theorem shellAverage_source_continuous {z : T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t)
    {r:ℝ} (hr:0<r) (hn:∀ t,r≠z t) : Continuous (fun t=>shellAverage r (z t)) := by
  have eq : (fun t=>shellAverage r (z t))=(fun t=>(log (r+z t)-log (r-z t))/(2*r*z t)) :=
    funext (fun t=>shellAverage_closed hr (zp t) (hn t))
  rw [eq]
  exact (((continuous_const.add zc).log (fun t=>(add_pos hr (zp t)).ne')).sub
        ((continuous_const.sub zc).log (fun t=>sub_ne_zero.mpr (hn t)))).div (continuous_const.mul zc)
        (fun t=>mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') (zp t).ne')

theorem logFlux_deriv (μ : Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) {a b:ℝ} (ha:0≤a) (gap:∀ t,z t≤a ∨ b≤z t) (α γ:ℝ)
    {r:ℝ} (hr:r∈Ioo a b) :
    HasDerivAt (logFlux μ z α γ)
      (γ*α*(α+1)*r^α-r^2*(∫ t,shellAverage r (z t) ∂μ)) r := by
  let K := Icc ((a+r)/2) ((r+b)/2)
  have kl {x} (hx:x∈K) : x∈Ioo a b := by
    obtain ⟨h₁,h₂⟩:=hx
    constructor <;> linarith [hr.1,hr.2]
  have hn (x) (hx:x∈K) (t) : x≠z t := by
    rcases gap t with h|h
    · exact ((kl hx).1.trans_le' h).ne'
    · exact ((kl hx).2.trans_le h).ne
  have kc := pressure_joint zc zp (K:=K) (fun x hx=>ha.trans_lt (kl hx).1) hn
  have dc := compact_integral_deriv μ (fun x t=>shellFlux (z t) x) (fun x t=>-(x^2)*shellAverage x (z t))
    (K:=K) (x:=r) isCompact_Icc (Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2]))
    (flux_joint zc zp).continuousOn (by change ContinuousOn (fun p:ℝ×T=> -(p.1^2)*shellAverage p.1 (z p.2)) _;apply ContinuousOn.mul _ kc;fun_prop)
    (fun t x hx=>shellFlux_deriv (ha.trans_lt (kl hx).1) (zp t) (hn x hx t))
  have rp := ha.trans_lt hr.1
  convert ((hasDerivAt_rpow_const (x:=r) (p:=α+1) (Or.inl rp.ne')).const_mul (γ*α)).add dc using 1
  · rfl
  · rw [integral_const_mul,add_sub_cancel_right];ring

/-- In the three-dimensional logarithmic Riesz problem, the Euler potential of a compact
probability family of strictly positive source-shell radii cannot attain its minimum at
both endpoints of a charge-free interval. The definition of logKernel agrees with the
spherical polar integral, including when the observation and source radii coincide. -/
theorem no_log_equilibrium_gap (μ : Measure T) [IsProbabilityMeasure μ] {z:T→ℝ}
    (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) {a b:ℝ} (ha:0<a) (hab:a<b)
    (gap:∀ t,z t≤a ∨ b≤z t)
    (ma:IsMinOn (logField μ z α γ) (Ioi 0) a) (mb:IsMinOn (logField μ z α γ) (Ioi 0) b) :
    False := by
  let P := fun u=>∫ t,logShell (2-α) (log (z t)) u ∂μ
  let F := logField μ z α γ
  let q := logFlux μ z α γ
  have hb:=ha.trans hab
  have lgap (t) : log (z t)≤log a ∨ log b≤log (z t) := by
    rcases gap t with h|h
    · exact Or.inl (log_le_log (zp _) h)
    · exact Or.inr (log_le_log hb h)
  have sc (t) := strictConvexOn_logShell (a:=log a) (b:=log b) (2-α) (log (z t)) (lgap t)
  have pc : StrictConvexOn ℝ (Ioo (log a) (log b)) P := by
    refine strictConvexOn_integral μ (convex_Ioo _ _) _ ?_ (fun t=>(sc t).convexOn) ?_
    · intro u hu
      have ur : exp u∈Ioo a b := by
        exact ⟨by simpa [exp_log ha] using exp_lt_exp.mpr hu.1,by simpa [exp_log hb] using exp_lt_exp.mpr hu.2⟩
      have nn (t) : exp u≠z t := by rcases gap t with h|h;exact (h.trans_lt ur.1).ne';exact (ur.2.trans_le h).ne
      apply compact_integrable
      simp only [logShell,exp_log (zp _)]
      apply continuous_const.mul
      exact shellAverage_source_continuous zc zp (exp_pos u) nn
    · rw [show {t | StrictConvexOn ℝ (Ioo (log a) (log b)) (logShell (2-α) (log (z t)))}=univ from
            eq_univ_of_forall sc,measure_univ];exact zero_lt_one
  have der (r) (hr:0<r) := logField_deriv μ zc zp α γ hr
  have qa : q a=0 := by
    have h := (ma.isLocalMin (Ioi_mem_nhds ha)).hasDerivAt_eq_zero (der a ha)
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 ha.ne')
  have qb : q b=0 := by
    have h := (mb.isLocalMin (Ioi_mem_nhds hb)).hasDerivAt_eq_zero (der b hb)
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hb.ne')
  have Fab : F b=F a := le_antisymm (isMinOn_iff.mp mb a ha) (isMinOn_iff.mp ma b hb)
  have fd (r) (hr:0<r) : HasDerivAt (fun x=>F x-F a) (q r/r^2) r := (der r hr).sub_const _
  apply no_gap_of_convex_pressure ha hab (A:=γ*α*(α+1)) (fun r=>F r-F a) (fun r=>q r/r^2) q
    (fun r=>r^2) (fun r=>r^α) P pc
  · exact fun r hr=>(fd r (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  · exact (logFlux_continuousOn μ zc zp α γ).mono (fun r hr=>ha.trans_le hr.1)
  · exact fun r hr=>fd r (ha.trans hr.1)
  · intro r hr;field_simp [(ha.trans hr.1).ne']
  · exact fun r hr=>sq_pos_of_pos (ha.trans hr.1)
  · exact fun r hr=>rpow_pos_of_pos (ha.trans hr.1) _
  · intro r hr
    have rp := ha.trans hr.1
    have ep : exp ((2-α)*log r)=r^(2-α) := by rw [rpow_def_of_pos rp,mul_comm]
    have prod : r^α*r^(2-α)=r^2 := by rw [←rpow_add rp,add_sub_cancel];norm_num
    have hd := logFlux_deriv μ zc zp ha.le gap α γ hr
    dsimp only [P,logShell]
    simp only [exp_log rp,exp_log (zp _),integral_const_mul,ep]
    convert hd using 1 <;> linear_combination -(∫ t,shellAverage r (z t) ∂μ)*prod
  · exact fun r hr=>sub_nonneg.mpr (isMinOn_iff.mp ma r (ha.trans hr.1))
  · exact sub_self _
  · exact sub_eq_zero.mpr Fab
  · exact qa
  · exact qb
end RieszAnnulus
end

section
namespace RieszAnnulus
open Real Set Filter MeasureTheory Topology

theorem shellPressure_lower {R r z:ℝ} (hr:0<r) (hz:0<z) (hR:r≤R) (hZ:z≤R) (hn:r≠z) :
    1/(4*R^2)≤shellAverage r z := by
  have rp := hr.trans_le hR
  let d := fun t:ℝ=>r^2+z^2-2*r*z*t
  have dpos (t) (ht:t∈Icc (-1:ℝ) 1) : 0<d t := by
    dsimp [d]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),mul_nonneg (show 0≤2*r*z by positivity) (sub_nonneg.mpr ht.2)]
  have dub (t) (ht:t∈Icc (-1:ℝ) 1) : d t≤4*R^2 := by
    dsimp [d]
    have s : r+z≤2*R := by linarith
    nlinarith [mul_nonneg (show 0≤2*r*z by positivity) (show 0≤t+1 by linarith [ht.1]),
      sq_le_sq₀ (by positivity : 0≤r+z) (by positivity : 0≤2*R) |>.mpr s]
  have hc : ContinuousOn (fun t=>1/d t) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_const.div (by dsimp [d];fun_prop) (fun t ht=>(dpos _ ht).ne')
  have h := intervalIntegral.integral_mono_on (μ:=volume) (a:=(-1:ℝ)) (b:=1) (by norm_num)
    (intervalIntegrable_const (c:=(1/(4*R^2):ℝ))) hc.intervalIntegrable
    (fun t ht=>one_div_le_one_div_of_le (dpos t ht) (dub t ht))
  simp only [intervalIntegral.integral_const,sub_neg_eq_add,one_add_one_eq_two,smul_eq_mul] at h
  change 1/(4*R^2)≤(∫ t in (-1:ℝ)..1,1/d t)/2
  linarith

theorem uniform_shellFlux_bound {R z r:ℝ} (hz:0<z) (hZ:z≤R) (hr:0≤r) (hR:r≤R) :
    shellFlux z r≤ -(r^3)/(12*R^2) := by
  let F := fun x=>shellFlux z x+x^3/(12*R^2)
  let v := fun x=>-(x^2)*shellAverage x z+3*x^2/(12*R^2)
  have rp := hz.trans_le hZ
  have fc : Continuous F := (shellFlux_continuous z).add ((continuous_id.pow 3).div_const _)
  have d (x:ℝ) (hx:0<x) (hn:x≠z) : HasDerivAt F (v x) x := by
    convert (shellFlux_deriv hx hz hn).add (((hasDerivAt_id x).pow 3).div_const (12*R^2)) using 1
    · rfl
    · simp [v]
  have mono (x y:ℝ) (px:0≤x) (xy:x≤y) (yr:y≤R) (apart:∀u∈Ioo x y,u≠z) : F y≤F x := by
    rcases xy.eq_or_lt with rfl|lt
    · exact le_rfl
    obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope F v lt fc.continuousOn
      (fun u hu=>d u (px.trans_lt hu.1) (apart _ hu))
    have pu:=px.trans_lt hu.1
    have h := shellPressure_lower pu hz (hu.2.le.trans yr) hZ (apart u hu)
    have vneg : v u≤0 := by
      have id : 3*u^2/(12*R^2)=u^2*(1/(4*R^2)) := by ring
      dsimp only [v];rw [id]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]
    rw [eq] at vneg
    exact le_of_not_gt (fun hf=>(not_lt_of_ge vneg) (div_pos (sub_pos.mpr hf) (sub_pos.mpr lt)))
  have u0 : shellFlux z 0=0 := by simp [shellFlux,radialNumerator,logPrimitive,log_neg_eq_log]
  have b : F r≤F 0 := by
    rcases le_total r z with rz|zr
    · exact mono 0 r le_rfl hr hR (fun u hu=>(hu.2.trans_le rz).ne)
    · exact (mono z r hz.le zr hR (fun u hu=>hu.1.ne')).trans (mono 0 z le_rfl hz.le hZ (fun u hu=>hu.2.ne))
  dsimp only [F] at b
  norm_num [u0] at b
  rw [neg_div]
  linarith

theorem uniform_logKernel_drop {R z r s:ℝ} (hz:0<z) (hZ:z≤R) (hr:0<r) (hrs:r<s) (hs:s≤R) :
    logKernel s z+s^2/(24*R^2)≤logKernel r z+r^2/(24*R^2) := by
  let F := fun x=>logKernel x z+x^2/(24*R^2)
  let v := fun x=>shellFlux z x/x^2+2*x/(24*R^2)
  have d (x:ℝ) (hx:0<x) : HasDerivAt F (v x) x := by
    convert (logKernel_deriv hx.ne' z).add (((hasDerivAt_id x).pow 2).div_const (24*R^2)) using 1
    · rfl
    · simp [v]
  obtain ⟨u,hu,eq⟩:=exists_hasDerivAt_eq_slope F v hrs
    (fun x hx=>(d x (hr.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx=>d x (hr.trans hx.1))
  have pu := hr.trans hu.1
  have q := uniform_shellFlux_bound hz hZ pu.le (hu.2.le.trans hs)
  have h : v u≤0 := by
    dsimp only [v]
    have div := div_le_div_of_nonneg_right q (sq_nonneg u)
    calc
      _ ≤ (-(u^3)/(12*R^2))/u^2+2*u/(24*R^2) := by linarith
      _ = 0 := by field_simp [pu.ne',(hz.trans_le hZ).ne'];ring
  rw [eq] at h
  exact le_of_not_gt (fun hf=>(not_lt_of_ge h) (div_pos (sub_pos.mpr hf) (sub_pos.mpr hrs)))

end RieszAnnulus
end

section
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
end

section
namespace RieszAnnulus
open Set Filter Real MeasureTheory Topology
open scoped ENNReal
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

/-- The three-dimensional logarithmic radial energy. -/
def radialEnergy (ν:Measure ℝ) (α γ:ℝ) := RieszVariation.energy logKernel (fun x=>γ*x^α) ν

def shellMinimal (ν:Measure ℝ) (α γ:ℝ) :=
  RieszVariation.shellMinimal logKernel (fun x=>γ*x^α) ν (Ioi 0)

theorem logKernel_measurable : Measurable (fun p:ℝ×ℝ=>logKernel p.1 p.2) := by
  unfold logKernel radialNumerator logPrimitive
  fun_prop

theorem kernel_source_continuous {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (r:ℝ) :
    Continuous (fun t=>logKernel r (z t)) :=
  ((numerator_joint zc zp).comp (show Continuous (fun t:T=>(r,t)) by fun_prop)).div_const _

def kernelMean (μ:Measure T) (z:T→ℝ) (r:ℝ) := ∫ t,logKernel r (z t) ∂μ

theorem kernelMean_eq (μ:Measure T) (z:T→ℝ) (r:ℝ) :
    kernelMean μ z r=(∫ t,radialNumerator (z t) r ∂μ)/r := by
  simp only [kernelMean,logKernel,integral_div]

theorem kernelMean_measurable (μ:Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) : Measurable (kernelMean μ z) := by
  simp_rw [show kernelMean μ z=(fun r=>(∫ t,radialNumerator (z t) r ∂μ)/r) by funext r;exact kernelMean_eq ..]
  exact (compact_integral_continuous μ (fun r t=>radialNumerator (z t) r) (numerator_joint zc zp)).measurable.div measurable_id

theorem kernelMean_continuousOn (μ:Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) : ContinuousOn (kernelMean μ z) (Ioi 0) := by
  rw [show kernelMean μ z=(fun r=>(∫ t,radialNumerator (z t) r ∂μ)/r) by funext r;exact kernelMean_eq ..]
  exact (compact_integral_continuous μ (fun r t=>radialNumerator (z t) r) (numerator_joint zc zp)).continuousOn.div continuousOn_id (fun _ hr=>ne_of_gt hr)

def meanPair (μ:Measure T) (z:T→ℝ) := ∫ t,kernelMean μ z (z t) ∂μ

def meanCost (μ:Measure T) (z:T→ℝ) (α γ : ℝ) := ∫ t, γ*(z t)^α ∂μ

theorem rpow_source_continuous {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) :
    Continuous (fun t=>γ*(z t)^α) :=
  continuous_const.mul (zc.rpow_const (fun t=>Or.inl (zp t).ne'))


theorem logKernel_symm_all (x y:ℝ) : logKernel x y=logKernel y x := by
  simp only [logKernel,radialNumerator,logPrimitive,show y-x=-(x-y) by ring,log_neg_eq_log,
    neg_sq,add_comm y x,div_eq_mul_inv,mul_inv_rev]
  ring

theorem mean_map (μ:Measure T) {z:T→ℝ} (zc:Continuous z) (r:ℝ) :
    RieszVariation.mean logKernel (μ.map z) r=kernelMean μ z r :=
  integral_map zc.measurable.aemeasurable
    ((logKernel_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

theorem finiteEnergy_map (μ:Measure T) [IsFiniteMeasure μ] {z:T→ℝ} (zc:Continuous z)
    (zp:∀ t,0<z t) (α γ:ℝ) :
    RieszVariation.FiniteEnergy logKernel (fun x=>γ*x^α) (μ.map z) := by
  refine ⟨logKernel_measurable,logKernel_symm_all,?_,?_,?_⟩
  · intro x
    exact (integrable_map_measure (logKernel_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable zc.measurable.aemeasurable).2
      (compact_integrable μ (kernel_source_continuous zc zp x))
  · rw [show RieszVariation.mean logKernel (μ.map z)=kernelMean μ z from funext (mean_map μ zc)]
    apply (integrable_map_measure (kernelMean_measurable μ zc zp).aestronglyMeasurable zc.measurable.aemeasurable).2
    have hc := kernelMean_continuousOn μ zc zp
    exact compact_integrable μ (hc.comp_continuous (f:=z) (g:=kernelMean μ z) zc zp)
  · apply (integrable_map_measure (show Measurable (fun x:ℝ=>γ*x^α) by fun_prop).aestronglyMeasurable zc.measurable.aemeasurable).2
    exact compact_integrable μ (rpow_source_continuous zc zp α γ)

theorem field_map (μ:Measure T) {z:T→ℝ} (zc:Continuous z) (α γ r:ℝ) :
    RieszVariation.field logKernel (fun x=>γ*x^α) (μ.map z) r=logField μ z α γ r := by
  rw [RieszVariation.field,mean_map μ zc]
  rfl

theorem shell_contact (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) (mins:shellMinimal (μ.map z) α γ) (t:T) :
    IsMinOn (logField μ z α γ) (Ioi 0) (z t) := by
  let c := RieszVariation.level logKernel (fun x=>γ*x^α) (μ.map z)
  have H := finiteEnergy_map μ zc zp α γ
  have pos : ∀ᵐ x∂μ.map z,x∈Ioi (0:ℝ) :=
    (ae_map_iff zc.measurable.aemeasurable measurableSet_Ioi).2 (ae_of_all _ zp)
  have e := ae_of_ae_map zc.measurable.aemeasurable (RieszVariation.euler_contact H mins pos)
  have ae : (fun s=>logField μ z α γ (z s))=ᵐ[μ] (fun _=>c) := by
    filter_upwards [e] with s hs
    rw [field_map μ zc] at hs
    exact hs
  have hc : Continuous (fun t=>kernelMean μ z (z t)) :=
    (kernelMean_continuousOn μ zc zp).comp_continuous (f:=z) (g:=kernelMean μ z) zc zp
  have eq := Measure.eq_of_ae_eq ae ((rpow_source_continuous zc zp α γ).add hc) continuous_const
  apply isMinOn_iff.mpr
  intro r hr
  have h:=RieszVariation.euler_lower H mins hr
  rw [field_map μ zc] at h
  change logField μ z α γ (z t)≤_
  calc
    _ = c := congrFun eq t
    _ ≤ _ := h

end RieszAnnulus
end

section
namespace RieszAnnulus
open Set Real Filter Topology MeasureTheory

theorem numerator_zero (r:ℝ) : radialNumerator r 0=0 := by
  simp [radialNumerator,logPrimitive,log_neg_eq_log]

theorem kernel_removable (r:ℝ) :
    Continuous (Function.update (logKernel r) 0 (radialNumeratorSlope r 0)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz:z=0
  · subst z
    have h := (radialNumerator_deriv r 0).continuousAt_div
    have ek : (fun x=>radialNumerator r x/x)=logKernel r := funext (fun x=>(logKernel_symm_all r x).symm)
    simpa only [numerator_zero,sub_zero,ek] using h
  · apply (continuousAt_update_of_ne hz).2
    have eq : logKernel r=(fun x=>radialNumerator r x/x) := funext (fun x=>logKernel_symm_all r x)
    rw [eq]
    exact (radialNumerator_deriv r z).continuousAt.div continuousAt_id hz

theorem integrable_logKernel_compact (ν:Measure ℝ) [IsFiniteMeasure ν]
    (kc:IsCompact ν.support) (r:ℝ) : Integrable (logKernel r) ν := by
  classical
  let f:=Function.update (logKernel r) 0 (radialNumeratorSlope r 0)
  have fi : Integrable f ν := by
    have h := (kernel_removable r).continuousOn.integrableOn_compact (μ:=ν) kc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (μ:=ν) (s:=ν.support) (Measure.support_mem_ae (μ:=ν))] at h
  have point : Integrable (({0}:Set ℝ).indicator (fun _=>logKernel r 0-f 0)) ν := by
    exact (integrable_const _).indicator (measurableSet_singleton 0)
  have eq : logKernel r=(fun x=>f x+({0}:Set ℝ).indicator (fun _=>logKernel r 0-f 0) x) := by
    funext x
    by_cases hx:x=0
    · subst x;simp
    · simp [f,hx,Function.update_of_ne hx]
  rw [eq]
  exact fi.add point

/-- Finite absolute pair energy is the sole interaction-integrability assumption for
a compact probability radius law. Every fixed-radius test shell has finite interaction. -/
theorem finiteEnergy_of_compact (ν:Measure ℝ) [IsProbabilityMeasure ν] (kc:IsCompact ν.support)
    {α:ℝ} (hp:0<α) (γ:ℝ)
    (pair:Integrable (fun p:ℝ×ℝ=>logKernel p.1 p.2) (ν.prod ν)) :
    RieszVariation.FiniteEnergy logKernel (fun x=>γ*x^α) ν := by
  refine ⟨logKernel_measurable,logKernel_symm_all,integrable_logKernel_compact ν kc,
    pair.integral_prod_left,?_⟩
  have hc : Continuous (fun x:ℝ=>γ*x^α) := continuous_const.mul (continuous_id.rpow_const fun _=>Or.inr hp.le)
  have h := hc.continuousOn.integrableOn_compact (μ:=ν) kc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (μ:=ν) (s:=ν.support) (Measure.support_mem_ae (μ:=ν))] at h
end RieszAnnulus
end

section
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
end

section
namespace RieszAnnulus
open Real Set Filter MeasureTheory Topology
variable {T : Type*} [PseudoMetricSpace T] [SecondCountableTopology T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

theorem support_radius_law (μ:Measure T) [μ.IsOpenPosMeasure] {z:T→ℝ} (zc:Continuous z) :
    (μ.map z).support=range z := by
  have kc := isCompact_range zc
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed kc.isClosed
    exact (ae_map_iff zc.measurable.aemeasurable kc.isClosed.measurableSet).2
      (ae_of_all _ (fun t=>mem_range_self t))
  · rintro _ ⟨t,rfl⟩
    apply (Measure.mem_support_iff_forall _).2
    intro U hU
    obtain ⟨V,hVU,ho,htV⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hVU)
    rw [Measure.map_apply zc.measurable ho.measurableSet]
    exact (ho.preimage zc).measure_pos μ ⟨t,htV⟩

theorem radius_between (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) (mins:shellMinimal (μ.map z) α γ)
    {x y c:ℝ} (hx:x∈range z) (hy:y∈range z) (hc:c∈Icc x y) : c∈range z := by
  by_contra hc'
  have kc := isCompact_range zc
  obtain ⟨a,ha⟩ := (kc.inter_right (isClosed_Iic (a:=c))).exists_isGreatest ⟨x,hx,hc.1⟩
  obtain ⟨b,hb⟩ := (kc.inter_right (isClosed_Ici (a:=c))).exists_isLeast ⟨y,hy,hc.2⟩
  have ac : a<c := lt_of_le_of_ne ha.1.2 (fun h=>hc' (h ▸ ha.1.1))
  have cb : c<b := lt_of_le_of_ne hb.1.2 (fun h=>hc' (h ▸ hb.1.1))
  have ag (t) : z t≤a ∨ b≤z t := by
    rcases le_total (z t) c with h|h
    · exact Or.inl (ha.2 ⟨mem_range_self t,h⟩)
    · exact Or.inr (hb.2 ⟨mem_range_self t,h⟩)
  obtain ⟨i,hi⟩:=ha.1.1
  obtain ⟨j,hj⟩:=hb.1.1
  exact no_log_equilibrium_gap μ zc zp α γ (hi ▸ zp i) (ac.trans cb) ag
    (hi ▸ shell_contact μ zc zp α γ mins i) (hj ▸ shell_contact μ zc zp α γ mins j)

/-- A compact probability family of positive source radii minimizing the
three-dimensional logarithmic radial energy under shell perturbations has interval
radius support. The assumptions on the compact parameterization encode a radius
law supported away from zero. -/
theorem radius_support_interval (μ:Measure T) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty T]
    {z:T→ℝ} (zc:Continuous z) (zp:∀ t,0<z t) (α γ:ℝ) (mins:shellMinimal (μ.map z) α γ) :
    ∃ a b:ℝ, 0<a ∧ a≤b ∧ (μ.map z).support=Icc a b := by
  obtain ⟨a,ha⟩ := (isCompact_range zc).exists_isLeast (range_nonempty z)
  obtain ⟨b,hb⟩ := (isCompact_range zc).exists_isGreatest (range_nonempty z)
  obtain ⟨t,ht⟩ := ha.1
  refine ⟨a,b,ht ▸ zp t,ha.2 hb.1,?_⟩
  rw [support_radius_law μ zc]
  exact Subset.antisymm (fun x hx=>⟨ha.2 hx,hb.2 hx⟩)
    (fun x hx=>radius_between μ zc zp α γ mins ha.1 hb.1 hx)
end RieszAnnulus
end

section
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
end

section
namespace RieszAnnulus
open Set Filter Real MeasureTheory Topology

theorem interval_of_positive_support (ν:Measure ℝ) [IsProbabilityMeasure ν] (kc:IsCompact ν.support)
    (pos:ν.support⊆Ioi 0) (α γ:ℝ) (m:shellMinimal ν α γ) :
    ∃ a b:ℝ,0<a ∧ a<b ∧ ν.support=Icc a b := by
  letI : CompactSpace ν.support := isCompact_iff_compactSpace.mp kc
  letI : Nonempty ν.support := (Measure.nonempty_support (μ:=ν) (by exact NeZero.ne ν)).to_subtype
  let z : ν.support→ℝ := Subtype.val
  have zp (t:ν.support) : 0<z t := pos t.property
  have min' : shellMinimal ((supportLaw ν).map z) α γ := by simpa [z,supportLaw_map] using m
  obtain ⟨a,b,ha,hab,hs⟩ := radius_support_interval (supportLaw ν) continuous_subtype_val zp α γ min'
  rw [show (supportLaw ν).map z=ν from supportLaw_map ν] at hs
  refine ⟨a,b,ha,lt_of_le_of_ne hab ?_,hs⟩
  rintro rfl
  have hz (t:ν.support) : z t=a := by
    have h : (t:ℝ)∈Icc a a := hs.subset t.property
    exact le_antisymm h.2 h.1
  let t : ν.support := ⟨a,hs.symm.subset ⟨le_rfl,le_rfl⟩⟩
  have low := shell_contact (supportLaw ν) continuous_subtype_val zp α γ min' t
  rw [show (t:ℝ)=a from rfl] at low
  exact no_single_shell (supportLaw ν) continuous_subtype_val ha hz α γ low

/-- For compact nonnegative radius laws of finite logarithmic pair energy and with no
origin atom, genuine shell-energy minimality forces the origin into the radius support
when the confinement power is at most two. For larger powers the radius support is a
nondegenerate closed interval at strictly positive distance from zero. -/
theorem logarithmic_radius_transition (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (kc:IsCompact ν.support) (pos:∀ᵐ r∂ν,0<r) {α:ℝ} (hp:0<α) (γ:ℝ)
    (pair:Integrable (fun p:ℝ×ℝ=>logKernel p.1 p.2) (ν.prod ν)) (m:shellMinimal ν α γ) :
    (α≤2→0∈ν.support) ∧ (2<α→∃ a b:ℝ,0<a ∧ a<b ∧ ν.support=Icc a b) := by
  have nn : ν.support⊆Ici (0:ℝ) := Measure.support_subset_of_isClosed isClosed_Ici (pos.mono (fun _ h=>h.le))
  constructor
  · intro ht
    by_contra hn
    letI : CompactSpace ν.support := isCompact_iff_compactSpace.mp kc
    letI : Nonempty ν.support := (Measure.nonempty_support (μ:=ν) (by exact NeZero.ne ν)).to_subtype
    have zp (t:ν.support) : 0<(t:ℝ) :=
      lt_of_le_of_ne (nn t.property) (fun e=>hn (e ▸ t.property))
    have h := no_subquadratic_annular_law (supportLaw ν) continuous_subtype_val zp hp ht γ
    exact h (by rwa [supportLaw_map])
  · intro ht
    obtain ⟨B,hB⟩ := kc.bddAbove
    let R:=max 1 B
    have hR : 0<R := zero_lt_one.trans_le (le_max_left _ _)
    have bd : ∀ᵐ r∂ν,r∈Ioc 0 R := by
      filter_upwards [pos,Measure.support_mem_ae (μ:=ν)] with r rp rs
      exact ⟨rp,(hB rs).trans (le_max_right _ _)⟩
    have H := finiteEnergy_of_compact ν kc hp γ pair
    have lower := fun (r:ℝ) (hr:0<r)=>RieszVariation.euler_lower H m (show r∈Ioi 0 from hr)
    have co := RieszVariation.euler_contact H m pos
    obtain ⟨δ,dpos,ds⟩ := superquadratic_hole_of_contacts ν γ (RieszVariation.level logKernel (fun x=>γ*x^α) ν)
      hR ht bd (fun r _=>H.integrable_section r) lower co
    exact interval_of_positive_support ν kc (fun r hr=>dpos.trans_le (ds hr)) α γ m

end RieszAnnulus
end

