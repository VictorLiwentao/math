module
public import SolvedProblems.RieszAnnulusGap
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
noncomputable section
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
