module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section

section
namespace ShortestInterval
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

def Model (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x, 0<f x) ∧ Integrable f ∧ (∫ x,f x)=1 ∧
    ∀ x, deriv (deriv (fun y => Real.log (f y))) x < -(1/2)

def normal : ℝ → ℝ := gaussianPDFReal 0 1
def scale : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem scale_pos : 0<scale := by unfold scale; positivity
theorem normal_formula (x : ℝ) : normal x=scale*Real.exp (-(x^2)/2) := by
  simp [normal,gaussianPDFReal,scale]

theorem normal_smooth : ContDiff ℝ ∞ normal := by
  rw [show normal=(fun x => scale*Real.exp (-(x^2)/2)) from funext normal_formula]
  fun_prop

theorem log_normal (x : ℝ) : Real.log (normal x)=Real.log scale-x^2/2 := by
  rw [normal_formula,Real.log_mul scale_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem normal_model : Model normal := by
  refine ⟨normal_smooth,fun x => gaussianPDFReal_pos 0 1 x one_ne_zero,
    integrable_gaussianPDFReal _ _,integral_gaussianPDFReal_eq_one 0 one_ne_zero,?_⟩
  have first : deriv (fun y => Real.log (normal y))=fun x => -x := by
    funext x
    rw [funext log_normal]
    have G := (hasDerivAt_const x (Real.log scale)).sub (((hasDerivAt_id x).pow 2).div_const 2)
    change HasDerivAt (fun y : ℝ => Real.log scale-y^2/2) _ x at G
    rw [G.deriv]
    simp <;> ring
  intro x
  rw [first]
  simp
  norm_num

theorem abs_bound {f : ℝ→ℝ} (hf : Continuous f) (sf : HasCompactSupport f) :
    ∃ M : ℝ, ∀ x, |f x|≤M := by
  obtain ⟨M,h⟩ := ((sf.isCompact_range hf).image continuous_abs).bddAbove
  exact ⟨M,fun x => h ⟨f x,mem_range_self x,rfl⟩⟩

end ShortestInterval
end

section
namespace ShortestInterval
open Filter Set MeasureTheory
open scoped Topology

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x,f y
def mass (f : ℝ→ℝ) (a b : ℝ) := ∫ x in a..b,f x

theorem mass_eq {f : ℝ→ℝ} (cf : Continuous f) (a b : ℝ) :
    mass f a b=primitive f b-primitive f a := by
  have h := intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 a)
    (cf.intervalIntegrable a b) (μ:=volume)
  unfold mass primitive; linarith

theorem primitive_deriv {f : ℝ→ℝ} (cf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt

theorem primitive_cont {f : ℝ→ℝ} (cf : Continuous f) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr (fun x => (primitive_deriv cf x).continuousAt)

theorem window_deriv {f : ℝ→ℝ} (cf : Continuous f) (b s : ℝ) :
    HasDerivAt (fun u => mass f (u-b) (u+b)) (f (s+b)-f (s-b)) s := by
  simp_rw [mass_eq cf]
  have hp := (primitive_deriv cf (s+b)).comp s ((hasDerivAt_id s).add_const b)
  have hm := (primitive_deriv cf (s-b)).comp s ((hasDerivAt_id s).sub_const b)
  have h := hp.sub hm
  change HasDerivAt (fun u => primitive f (u+b)-primitive f (u-b)) _ s at h
  simpa only [mul_one] using h

theorem equal_mass_shift {b : ℝ} (hb : 0≤b) (s : ℝ) :
    mass normal (s-b) (s+b) ≤ mass normal (-b) b := by
  let F := fun u => mass normal (u-b) (u+b)
  let f' := fun u => normal (u+b)-normal (u-b)
  have hd (x : ℝ) : HasDerivAt F (f' x) x := window_deriv normal_smooth.continuous b x
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have sign {x y : ℝ} (h : y^2 ≤ x^2) : normal x ≤ normal y := by
    rw [normal_formula,normal_formula]
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    exact Real.exp_le_exp.mpr (by linarith)
  have central : F 0=mass normal (-b) b := by simp [F]
  rw [←central]
  change F s ≤ F 0
  rcases le_total s 0 with hs|hs
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic (0:ℝ)) cont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) _ hs le_rfl hs
    intro x hx
    have h := @interior_subset _ _ (Iic (0:ℝ)) x hx
    change x≤0 at h
    apply sub_nonneg.mpr
    exact sign (by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hb])
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ)) cont.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) _ le_rfl hs hs
    intro x hx
    have h := @interior_subset _ _ (Ici (0:ℝ)) x hx
    change 0≤x at h
    exact sub_nonpos.mpr (sign (by nlinarith [mul_nonneg h hb]))

theorem centered_interval {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ b : ℝ, 0<b ∧ mass normal (-b) b=α := by
  let F := fun b => mass normal (-b) b
  have C := primitive_cont normal_smooth.continuous
  have cont : Continuous F := by
    dsimp [F]; simp_rw [mass_eq normal_smooth.continuous]; exact C.sub (C.comp continuous_neg)
  have lim : Tendsto F atTop (𝓝 1) := by
    rw [←normal_model.2.2.2.1]
    exact intervalIntegral_tendsto_integral normal_model.2.2.1 tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim (lt_mem_nhds hα'))).exists
  have zero : F 0=0 := by simp [F,mass]
  obtain ⟨b,hb,eq⟩ := intermediate_value_Icc hz.le cont.continuousOn
    (show α∈Icc (F 0) (F z) from ⟨by rw [zero];exact hα.le,hz'.le⟩)
  exact ⟨b,hb.1.lt_of_ne (by rintro rfl; linarith),eq⟩

/-- The target length is specified by a feasible interval and universal minimality. -/
def Shortest (α : ℝ) (f : ℝ→ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∃ a, α≤mass f a (a+L)) ∧ ∀ a b, a≤b → α≤mass f a b → L≤b-a

theorem normal_shortest {α b : ℝ} (bpos : 0<b) (bm : mass normal (-b) b=α) :
    Shortest α normal (2*b) := by
  refine ⟨by positivity, ⟨-b,by rw [show -b+2*b=b by ring,bm]⟩,?_⟩
  intro a z _ am
  by_contra! tooShort
  have longer := intervalIntegral.intervalIntegral_pos_of_pos
    (normal_smooth.continuous.intervalIntegrable z (a+2*b)) normal_model.2.1 (by linarith)
  have add := intervalIntegral.integral_add_adjacent_intervals
    (normal_smooth.continuous.intervalIntegrable a z) (normal_smooth.continuous.intervalIntegrable z (a+2*b))
    (μ:=volume)
  have max := equal_mass_shift bpos.le (a+b)
  rw [show a+b-b=a by ring, show a+b+b=a+2*b by ring,bm] at max
  unfold mass at am max
  linarith

end ShortestInterval
end

section
namespace ShortestInterval
open Filter Set MeasureTheory
open scoped Topology ContDiff

theorem shortest_exists {α : ℝ} (hp : 0<α) (hp' : α<1) {f : ℝ→ℝ} (hf : Model f) :
    ∃ L, Shortest α f L := by
  let cf := hf.1.continuous
  let int := hf.2.2.1
  have lim : Tendsto (fun t : ℝ => mass f (-t) t) atTop (𝓝 1) := by
    rw [←hf.2.2.2.1]
    exact intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have mx : max α (1-α)<1 := max_lt hp' (by linarith)
  obtain ⟨R,Rpos,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim (lt_mem_nhds mx))).exists
  have middle : α < mass f (-R) R := (le_max_left _ _).trans_lt hm
  have big : 1-α < mass f (-R) R := (le_max_right _ _).trans_lt hm
  have total := integral_add_compl (s:=Ioc (-R) R) measurableSet_Ioc int
  change (∫ x in Ioc (-R) R, f x)+(∫ x in (Ioc (-R) R)ᶜ, f x)=_ at total
  have away (a b : ℝ) (ab : a≤b) (am : α≤mass f a b) : a≤R ∧ -R≤b := by
    have hit : ¬ Ioc a b ⊆ (Ioc (-R) R)ᶜ := by
      intro sub
      have le := setIntegral_mono_set (μ:=volume) (s:=Ioc a b) (t:=(Ioc (-R) R)ᶜ)
        int.integrableOn (ae_of_all _ fun x => (hf.2.1 x).le) (ae_of_all _ fun _ hx => sub hx)
      unfold mass at am big
      rw [intervalIntegral.integral_of_le ab] at am
      rw [intervalIntegral.integral_of_le (by linarith : -R≤R)] at big
      rw [hf.2.2.2.1] at total
      linarith
    constructor
    · by_contra! h
      apply hit
      intro x hx hy
      exact (h.trans hx.1).not_ge hy.2
    · by_contra! h
      apply hit
      intro x hx hy
      exact (hy.1.trans_le hx.2).not_ge h.le
  let B : Set (ℝ × ℝ) := Icc (-(3*R)) (3*R) ×ˢ Icc (-(3*R)) (3*R)
  let K := B ∩ {q : ℝ×ℝ | q.1≤q.2 ∧ α≤mass f q.1 q.2}
  have cm : Continuous (fun q : ℝ×ℝ => mass f q.1 q.2) := by
    simp_rw [mass_eq cf]
    exact ((primitive_cont cf).comp continuous_snd).sub ((primitive_cont cf).comp continuous_fst)
  have cp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_const cm))
  have inside : (-R,R)∈K := ⟨⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,by linarith,middle.le⟩
  obtain ⟨m,mem,min⟩ := cp.exists_isMinOn ⟨_,inside⟩ (continuous_snd.sub continuous_fst).continuousOn
  let L := m.2-m.1
  have cap : L≤2*R := by have h := min inside; change m.2-m.1≤R-(-R) at h; dsimp [L];linarith
  refine ⟨L,sub_nonneg.mpr mem.2.1,⟨m.1,?_⟩,?_⟩
  · dsimp [L]; simpa using mem.2.2
  · intro a b ab am
    by_cases wide : 2*R≤b-a
    · exact cap.trans wide
    obtain ⟨ha,hb⟩ := away a b ab am
    have small := lt_of_not_ge wide
    have candidate : (a,b)∈K :=
      ⟨⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,ab,am⟩
    exact min candidate

theorem mass_shorter {f : ℝ→ℝ} (cf : Continuous f) {α a b : ℝ} (ap : 0<α)
    (ab : a≤b) (h : α<mass f a b) : ∃ z, a≤z ∧ z<b ∧ mass f a z=α := by
  have c : Continuous (fun t => mass f a t) := by
    simp_rw [mass_eq cf]; exact (primitive_cont cf).sub continuous_const
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc ab c.continuousOn
    (show α∈Icc (mass f a a) (mass f a b) from ⟨by simpa [mass] using ap.le,h.le⟩)
  exact ⟨z,hz.1,hz.2.lt_of_ne (by rintro rfl; exact h.ne eq.symm),eq⟩

theorem shortest_stationary {f : ℝ→ℝ} (cf : Continuous f) {α L : ℝ} (ap : 0<α)
    (h : Shortest α f L) {a : ℝ} (cover : α≤mass f a (a+L)) : f (a+L)=f a := by
  let F (u : ℝ) := mass f u (u+L)
  have max (u : ℝ) : F u≤α := by
    by_contra! bigger
    obtain ⟨z,uz,small,eq⟩ := mass_shorter cf ap (show u≤u+L by linarith [h.1]) bigger
    have bound := h.2.2 u z uz eq.ge
    linarith
  have loc : IsLocalMax F a := Eventually.of_forall fun u => (max u).trans cover
  have dif : HasDerivAt F (f (a+L)-f a) a := by
    simp only [F,mass_eq cf]
    have hu := (primitive_deriv cf (a+L)).comp a ((hasDerivAt_id a).add_const L)
    have d := hu.sub (primitive_deriv cf a)
    change HasDerivAt (fun u => primitive f (u+L)-primitive f u) _ a at d
    simpa using d
  rw [←sub_eq_zero,←dif.deriv,loc.deriv_eq_zero]

/-- Strict concavity of the log density makes the two endpoint densities equal at a
unique possible shift of the optimal window. -/
theorem shortest_unique {α : ℝ} (hp : 0<α) (hp' : α<1) {f : ℝ→ℝ} (hf : Model f) :
    ∃ L, Shortest α f L ∧ ∃! a, α≤mass f a (a+L) := by
  obtain ⟨L,h⟩ := shortest_exists hp hp' hf
  obtain ⟨a,ha⟩ := h.2.1
  have lp : 0<L := h.1.lt_of_ne (by rintro rfl; simp [mass] at ha; linarith)
  let g (x : ℝ) := Real.log (f x)
  have hg : Differentiable ℝ g := (hf.1.differentiable (by simp)).log (fun x => (hf.2.1 x).ne')
  have neg : StrictAnti (deriv g) := strictAnti_of_deriv_neg (fun x => (hf.2.2.2.2 x).trans (by norm_num))
  let jump (x : ℝ) := g (x+L)-g x
  have dec : StrictAnti jump := by
    apply strictAnti_of_deriv_neg
    intro x
    have dh := ((hg _).hasDerivAt.comp x ((hasDerivAt_id x).add_const L)).sub (hg x).hasDerivAt
    change HasDerivAt jump _ x at dh
    rw [dh.deriv,mul_one]
    exact sub_neg.mpr (neg (by linarith : x<x+L))
  have atzero (u : ℝ) (hu : α≤mass f u (u+L)) : jump u=0 :=
    sub_eq_zero.mpr (congrArg Real.log (shortest_stationary hf.1.continuous hp h hu))
  exact ⟨L,h,a,ha,fun z hz => dec.injective ((atzero z hz).trans (atzero a ha).symm)⟩

end ShortestInterval
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped ContDiff Topology

abbrev Report := ℝ × ℝ
def width (I : Report) := I.2-I.1
def covered (f : ℝ → ℝ) (I : Report) := mass f I.1 I.2

/-- All different reports of at most this width are infeasible. -/
def Truth (α : ℝ) (f : ℝ → ℝ) (I : Report) :=
  0 < width I ∧ covered f I = α ∧
    ∀ J, 0 ≤ width J → width J ≤ width I → J ≠ I → covered f J < α

def Weak (α : ℝ) (f : ℝ → ℝ) (I : Report) :=
  0 < width I ∧ covered f I = α ∧
    ∀ J, 0 ≤ width J → width J ≤ width I → covered f J ≤ α

def Density (f : ℝ → ℝ) :=
  ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1

def PositiveDensity (f : ℝ → ℝ) := Density f ∧ ∀ x, 0 < f x

def expScore (s : Report → ℝ → ℝ) (f : ℝ → ℝ) (I : Report) := ∫ x, s I x * f x
def Proper (α : ℝ) (s : Report → ℝ → ℝ) :=
  ∀ f I, PositiveDensity f → Truth α f I →
    ∀ J, 0 < width J → Integrable (fun x => s J x * f x) ∧
      (J ≠ I → expScore s f I < expScore s f J)

def affineNormal (p q x : ℝ) := p * normal (p*x+q)

theorem affineNormal_positive {p : ℝ} (hp : 0<p) (q : ℝ) : PositiveDensity (affineNormal p q) := by
  let g (x : ℝ) := normal (x+q)
  have gs : ContDiff ℝ ∞ (affineNormal p q) := by
    unfold affineNormal; exact contDiff_const.mul (normal_smooth.comp (by fun_prop))
  have pos (x : ℝ) : 0<affineNormal p q x := mul_pos hp (normal_model.2.1 _)
  have ig : Integrable g := normal_model.2.2.1.comp_add_right q
  have ip := (integrable_comp_mul_left_iff g hp.ne').2 ig
  refine ⟨⟨gs,fun x => (pos x).le,ip.const_mul p,?_⟩,pos⟩
  change (∫ x,p*g (p*x))=1
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hp)]
  dsimp [g]
  rw [integral_add_right_eq_self,normal_model.2.2.2.1]
  simp [smul_eq_mul,hp.ne']

theorem affineNormal_mass {p : ℝ} (hp : 0<p) (q a b : ℝ) :
    mass (affineNormal p q) a b=mass normal (p*a+q) (p*b+q) := by
  unfold mass affineNormal
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add normal hp.ne']
  simp [smul_eq_mul,←mul_assoc,hp.ne']

theorem normal_truth {α r : ℝ} (ha : 0<α) (ha' : α<1) (hr : 0<r)
    (hm : mass normal (-r) r=α) : Truth α normal (-r,r) := by
  have cent := normal_shortest hr hm
  obtain ⟨L,hL,a,ha0,un⟩ := shortest_unique ha ha' normal_model
  have len : L=2*r := by
    apply le_antisymm
    · have h := hL.2.2 (-r) r (by linarith) hm.ge; linarith
    · have h := cent.2.2 a (a+L) (by linarith [hL.1]) ha0; linarith
  subst L
  have ac : -r=a := un (-r) (by simpa only [show -r+2*r=r by ring] using hm.ge)
  refine ⟨by change 0<r-(-r);linarith,hm,?_⟩
  rintro ⟨x,y⟩ hxy hw ne
  change 0≤y-x at hxy
  change y-x≤r-(-r) at hw
  change mass normal x y < α
  by_contra! mx
  have h := cent.2.2 x y (by linarith) mx
  have eq : x+2*r=y := by linarith
  have cx := un x (by simpa only [eq] using mx)
  exact ne (Prod.ext (cx.trans ac.symm) (by change y=r;linarith))

/-- Every positive-length report is pinned by a Gaussian with that exact coverage. -/
theorem pin {α : ℝ} (ha : 0<α) (ha' : α<1) (I : Report) (hI : 0<width I) :
    ∃ p q : ℝ, 0<p ∧ Truth α (affineNormal p q) I := by
  obtain ⟨r,hr,hm⟩ := centered_interval ha ha'
  have hn := normal_truth ha ha' hr hm
  let p := 2*r/width I
  let q := -r-p*I.1
  have hp : 0<p := div_pos (by linarith) hI
  have et : p*width I=2*r := div_mul_cancel₀ _ hI.ne'
  have l : p*I.1+q = -r := by dsimp [q];ring
  have u : p*I.2+q=r := by unfold width at et; dsimp [q]; nlinarith
  refine ⟨p,q,hp,hI,?_,?_⟩
  · unfold covered; rw [affineNormal_mass hp,l,u,hm]
  · intro J hJ size ne
    unfold covered; rw [affineNormal_mass hp]
    apply hn.2.2 (p*J.1+q,p*J.2+q)
    · change 0≤p*J.2+q-(p*J.1+q)
      have h := mul_nonneg hp.le hJ; unfold width at h; nlinarith
    · change p*J.2+q-(p*J.1+q)≤r-(-r)
      have h := mul_le_mul_of_nonneg_left size hp.le; rw [et] at h; unfold width at h; nlinarith
    · intro eq
      have x := congrArg Prod.fst eq
      have y := congrArg Prod.snd eq
      change p*J.1+q = -r at x
      change p*J.2+q = r at y
      apply ne
      exact Prod.ext ((mul_right_inj' hp.ne').mp (by linarith)) ((mul_right_inj' hp.ne').mp (by linarith))


def mixture (f g : ℝ → ℝ) (t x : ℝ) := (1-t)*f x+t*g x

theorem mix_positive {f g : ℝ → ℝ} (hf : Density f) (hg : PositiveDensity g)
    {t : ℝ} (ht : 0<t) (ht' : t<1) : PositiveDensity (mixture f g t) := by
  have pos (x : ℝ) : 0<mixture f g t x := add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith) (hf.2.1 x)) (mul_pos ht (hg.2 x))
  refine ⟨⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1.1),fun x => (pos x).le,
    (hf.2.2.1.const_mul _).add (hg.1.2.2.1.const_mul _),?_⟩,pos⟩
  unfold mixture
  rw [integral_add (hf.2.2.1.const_mul _) (hg.1.2.2.1.const_mul _),
    integral_const_mul,integral_const_mul,hf.2.2.2,hg.1.2.2.2]
  ring

theorem mix_covered {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) (I : Report) :
    covered (mixture f g t) I=(1-t)*covered f I+t*covered g I := by
  unfold covered mass mixture
  rw [intervalIntegral.integral_add ((hf.intervalIntegrable _ _).const_mul _)
    ((hg.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem mix_truth {α : ℝ} {I : Report} {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : Weak α f I) (hg : Truth α g I) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    Truth α (mixture f g t) I := by
  refine ⟨hf.1,?_,?_⟩
  · rw [mix_covered cf cg,hf.2.1,hg.2.1];ring
  · intro J ord size ne
    rw [mix_covered cf cg]
    have h := mul_le_mul_of_nonneg_left (hf.2.2 J ord size) (sub_nonneg.mpr ht'.le)
    have k := mul_lt_mul_of_pos_left (hg.2.2 J ord size ne) ht
    linarith

theorem mix_score {s : Report → ℝ → ℝ} {I : Report} {f g : ℝ → ℝ}
    (hf : Integrable (fun x => s I x*f x)) (hg : Integrable (fun x => s I x*g x)) (t : ℝ) :
    expScore s (mixture f g t) I=(1-t)*expScore s f I+t*expScore s g I := by
  unfold expScore
  simp_rw [show ∀ x, s I x*mixture f g t x=(1-t)*(s I x*f x)+t*(s I x*g x) by
    intro x;unfold mixture;ring]
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]

theorem limit_score_le {s : Report → ℝ → ℝ} {α : ℝ} (hs : Proper α s)
    {P G : ℝ → ℝ} (denP : Density P) (denG : PositiveDensity G) {I J : Report}
    (wp : Weak α P I) (wg : Truth α G I) (lenJ : 0<width J) :
    expScore s P I ≤ expScore s P J := by
  by_cases same : J=I
  · subst J;rfl
  have plus {t : ℝ} (ht : 0<t) (ht' : t<1) := hs _ I (mix_positive denP denG ht ht')
    (mix_truth denP.1.continuous denG.1.1.continuous wp wg ht ht')
  have intP (K : Report) (lk : 0<width K) : Integrable (fun x => s K x*P x) := by
    have half := (plus (t:=(1/2:ℝ)) (by norm_num) (by norm_num) K lk).1
    have gi := (hs _ I denG wg K lk).1
    have diff := (half.const_mul 2).sub gi
    apply diff.congr (ae_of_all _ fun x => ?_)
    change 2*(s K x*mixture P G (1/2) x)-s K x*G x=s K x*P x
    unfold mixture;ring
  let F (K : Report) (t : ℝ) := (1-t)*expScore s P K+t*expScore s G K
  have lt {t : ℝ} (ht : 0<t) (ht' : t<1) : F I t<F J t := by
    have h := (plus ht ht' J lenJ).2 same
    rw [mix_score (intP I wp.1) (hs _ I denG wg I wp.1).1,
      mix_score (intP J lenJ) (hs _ I denG wg J lenJ).1] at h
    exact h
  have lim (K : Report) : Tendsto (F K) (𝓝[>] (0:ℝ)) (𝓝 (F K 0)) := by
    apply ContinuousWithinAt.tendsto
    exact (by dsimp [F];fun_prop : Continuous (F K)).continuousWithinAt
  have h : F I 0≤F J 0 := le_of_tendsto_of_tendsto (lim I) (lim J) <| by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    exact (lt ht ht').le
  simpa [F] using h

/-- Two intervals weakly optimal at a common limiting density have the same expected score,
including when that density has zeros and lies outside the strictly positive scoring domain. -/
theorem limiting_tie {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Proper α s)
    {P : ℝ → ℝ} (den : Density P) {I J : Report} (wi : Weak α P I) (wj : Weak α P J) :
    expScore s P I=expScore s P J := by
  obtain ⟨p,q,hp,hi⟩ := pin ha ha' I wi.1
  obtain ⟨p',q',hp',hj⟩ := pin ha ha' J wj.1
  exact le_antisymm (limit_score_le hs den (affineNormal_positive hp q) wi hi wj.1)
    (limit_score_le hs den (affineNormal_positive hp' q') wj hj wi.1)

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open MeasureTheory

def Optimum (s : Report → ℝ → ℝ) (f : ℝ → ℝ) (I : Report) :=
  ∀ J, 0<width J → Integrable (fun x => s J x*f x) ∧ (J≠I → expScore s f I<expScore s f J)

/-- The analytic score comparison needs Gaussian strictness and ties on compact limiting laws. -/
def Basis (α : ℝ) (s : Report → ℝ → ℝ) :=
  (∀ p q, 0<p → ∀ I,Truth α (affineNormal p q) I → Optimum s (affineNormal p q) I) ∧
  (∀ f,Density f → HasCompactSupport f → ∀ I J, Weak α f I → Weak α f J →
    expScore s f I=expScore s f J)

theorem smooth_basis {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Proper α s) :
    Basis α s :=
  ⟨fun _ q hp I h => hs _ I (affineNormal_positive hp q) h,
    fun _ df _ _ _ wi wj => limiting_tie ha ha' hs df wi wj⟩

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory Function ShortestInterval Bornology Metric
open scoped ContDiff Topology

def Patch (f : ℝ → ℝ) (U : Set ℝ) := Density f ∧ HasCompactSupport f ∧ support f ⊆ U

theorem patch_exists {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) : ∃ f, Patch f U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hs,hc,sm,rangeb,atx⟩ := exists_contDiff_tsupport_subset (n:=⊤) (ho.mem_nhds hx)
  have nn : 0≤b := fun y => (rangeb (mem_range_self y)).1
  let m := ∫ y,b y
  have pos : 0<m := sm.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc nn
    (show b x≠0 by rw [atx]; norm_num)
  let f (x : ℝ) := m⁻¹*b x
  refine ⟨f,⟨contDiff_const.mul sm,fun x => mul_nonneg (inv_nonneg.mpr pos.le) (nn x),
    (sm.continuous.integrable_of_hasCompactSupport hc).const_mul _,?_⟩,hc.mul_left,?_⟩
  · dsimp [f];rw [integral_const_mul];exact inv_mul_cancel₀ pos.ne'
  · intro y hy
    apply hs
    apply subset_tsupport b
    exact right_ne_zero_of_mul (show m⁻¹*b y≠0 from hy)

theorem score_locallyIntegrable {α : ℝ} (ha : 0<α) (ha' : α<1)
    {s : Report → ℝ → ℝ} (hs : Basis α s) {I : Report} (hI : 0<width I) :
    LocallyIntegrable (s I) volume := by
  obtain ⟨p,q,hp,w⟩ := pin ha ha' I hI
  let g := affineNormal p q
  have den : PositiveDensity g := affineNormal_positive hp q
  have ig := (hs.1 p q hp I w I hI).1.locallyIntegrable
  have cont : Continuous (fun x => (g x)⁻¹) := den.1.1.continuous.inv₀ fun x => (den.2 x).ne'
  have h := ig.mul_continuous cont
  convert h using 1
  funext x
  simp [g, mul_assoc,(den.2 x).ne']

theorem patch_score_integrable {s : ℝ → ℝ} (hs : LocallyIntegrable s volume)
    {f : ℝ → ℝ} {U : Set ℝ} (hf : Patch f U) : Integrable (fun x => f x*s x) :=
  hs.integrable_smul_left_of_hasCompactSupport hf.1.1.continuous hf.2.1

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory Function ShortestInterval Bornology Metric
open scoped ContDiff Topology

theorem patch_test_constant {U : Set ℝ} (uopen : IsOpen U) (ub : IsBounded U)
    {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) {c : ℝ}
    (h : ∀ f, Patch f U → (∫ x,f x*v x)=c) : ∀ᵐ x, x ∈ U → v x=c := by
  have loc : LocallyIntegrable (fun x => v x-c) volume := hv.sub continuous_const.locallyIntegrable
  have kill (f : ℝ → ℝ) (cf : ContDiff ℝ ∞ f) (comp : HasCompactSupport f)
      (sup : support f ⊆ U) (nn : 0≤f) : (∫ x,f x*(v x-c))=0 := by
    by_cases nz : ∃ x, f x≠0
    · obtain ⟨x,hx⟩ := nz
      let m := ∫ x,f x
      have pos : 0<m := cf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero comp nn hx
      let z (y : ℝ) := m⁻¹*f y
      have iz := cf.continuous.integrable_of_hasCompactSupport (μ:=volume) comp
      have patch : Patch z U := by
        refine ⟨⟨contDiff_const.mul cf,fun y => mul_nonneg (inv_nonneg.mpr pos.le) (nn y),
          iz.const_mul _,?_⟩,comp.mul_left,?_⟩
        · dsimp [z];rw [integral_const_mul];exact inv_mul_cancel₀ pos.ne'
        · intro y hy;exact sup (right_ne_zero_of_mul (show m⁻¹*f y≠0 from hy))
      have heq := h z patch
      simp only [z,mul_assoc,integral_const_mul] at heq
      have fi : Integrable (fun y => f y*v y) := hv.integrable_smul_left_of_hasCompactSupport
        cf.continuous comp
      simp_rw [mul_sub]
      rw [integral_sub fi (iz.mul_const _),integral_mul_const]
      change _-m*c=0
      rw [←heq,←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,sub_self]
    · push_neg at nz; simp [nz]
  have vanish := uopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (loc.locallyIntegrableOn U) <| by
    intro φ cφ kφ sφ
    obtain ⟨χ,cχ,rχ,sχ,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) uopen
      (isClosed_tsupport φ) sφ
    have kχ : HasCompactSupport χ := by
      apply HasCompactSupport.of_support_subset_isCompact ub.isCompact_closure
      exact sχ.subset.trans subset_closure
    obtain ⟨C,hC⟩ := abs_bound cφ.continuous kφ
    let M := |C|
    let b (x : ℝ) := M*χ x
    have sm : ContDiff ℝ ∞ b := contDiff_const.mul cχ
    have k : HasCompactSupport b := kχ.mul_left
    have nn (x : ℝ) : 0≤b x := mul_nonneg (abs_nonneg _) (rχ (mem_range_self x)).1
    have sb : support b⊆U := fun _ hx => sχ ▸ right_ne_zero_of_mul (show _≠0 from hx)
    have splus : support (φ+b)⊆U := (support_add _ _).trans
      (union_subset (subset_tsupport φ |>.trans sφ) sb)
    have pos (x : ℝ) : 0≤(φ+b) x := by
      by_cases hx : φ x=0
      · simpa [hx] using nn x
      have ox := (one x).mp (subset_tsupport φ hx)
      change 0≤φ x+M*χ x
      rw [ox,mul_one]
      linarith [(abs_le.mp (hC x)).1,le_abs_self C]
    have v1 := kill (φ+b) (cφ.add sm) (kφ.add k) splus pos
    have v2 := kill b sm k sb nn
    have iφ : Integrable (fun x => φ x*(v x-c)) :=
      loc.integrable_smul_left_of_hasCompactSupport cφ.continuous kφ
    have ib : Integrable (fun x => b x*(v x-c)) :=
      loc.integrable_smul_left_of_hasCompactSupport sm.continuous k
    simp only [Pi.add_apply,add_mul,integral_add iφ ib,v2,add_zero] at v1
    exact v1
  filter_upwards [vanish] with x hx ux
  exact sub_eq_zero.mp (hx ux)

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory Function ShortestInterval
open scoped ContDiff Topology

/-- Dilating and translating a compact test density produces arbitrarily little mass in
every window of a prescribed width, on the desired side of any finite cutoff. -/
theorem diffuse (T : ℝ) {M δ : ℝ} (hm : 0≤M) (hd : 0<δ) :
    ∃ f, Patch f (Ioi T) ∧ ∀ I, 0≤width I → width I≤M → covered f I≤δ := by
  obtain ⟨b,hb⟩ := patch_exists isOpen_Ioo (nonempty_Ioo.mpr (by norm_num : (0:ℝ)<1))
  obtain ⟨C,hC⟩ := abs_bound hb.1.1.continuous hb.2.1
  have c0 : 0≤C := (abs_nonneg _).trans (hC 0)
  let p := δ/((C+1)*(M+1))
  let q := -p*T
  have hp : 0<p := div_pos hd (mul_pos (by linarith) (by linarith))
  have eq : p*((C+1)*(M+1))=δ := div_mul_cancel₀ _ (by positivity)
  let f (x : ℝ) := p*b (p*x+q)
  have cs : ContDiff ℝ ∞ f := contDiff_const.mul (hb.1.1.comp (by fun_prop))
  have nn (x : ℝ) : 0≤f x := mul_nonneg hp.le (hb.1.2.1 _)
  have inc {x : ℝ} (hx : x∈support f) : T<x ∧ x<T+1/p := by
    have a := hb.2.2 (right_ne_zero_of_mul (show p*b (p*x+q)≠0 from hx))
    obtain ⟨l,u⟩ := a
    change 0<p*x+q at l; change p*x+q<1 at u
    dsimp [q] at l u
    constructor
    · exact lt_of_mul_lt_mul_left (by linarith : p*T<p*x) hp.le
    · have eq' : (1/p)*p=1 := div_mul_cancel₀ _ hp.ne'
      exact lt_of_mul_lt_mul_right (by nlinarith : x*p < (T+1/p)*p) hp.le
  have k : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=T) (b:=T+1/p)) (fun _ hx => ⟨(inc hx).1.le,(inc hx).2.le⟩)
  have den : Density f := by
    refine ⟨cs,nn,cs.continuous.integrable_of_hasCompactSupport k,?_⟩
    unfold f
    rw [integral_const_mul,show (∫ x,b (p*x+q))=(∫ x,(fun y => b (y+q)) (p*x)) from rfl,
      Measure.integral_comp_mul_left (fun y => b (y+q)) p,abs_of_pos (inv_pos.mpr hp)]
    rw [integral_add_right_eq_self,hb.1.2.2.2]
    simp [hp.ne']
  refine ⟨f,⟨den,k,fun _ h => (inc h).1⟩,?_⟩
  intro I ord small
  have bound (x : ℝ) : ‖f x‖ ≤ p*C := by
    rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) hp.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=I.1) (b:=I.2)
    (fun x _ => bound x)
  change |covered f I|≤p*C*|width I| at h
  rw [abs_of_nonneg ord] at h
  have z : C*M≤(C+1)*(M+1) := by nlinarith
  calc
    covered f I ≤ |covered f I| := le_abs_self _
    _ ≤ p*C*width I := h
    _ ≤ p*C*M := mul_le_mul_of_nonneg_left small (mul_nonneg hp.le c0)
    _ = p*(C*M) := mul_assoc _ _ _
    _ ≤ p*((C+1)*(M+1)) := mul_le_mul_of_nonneg_left z hp.le
    _ = δ := eq

def Apart (M : ℝ) (f g : ℝ → ℝ) :=
  ∀ x ∈ support f, ∀ y ∈ support g, M < |x-y|

theorem window_diameter (I : Report) {x y : ℝ} (hx : x∈Ioc I.1 I.2) (hy : y∈Ioc I.1 I.2) :
    |x-y|≤width I := by
  change |x-y|≤I.2-I.1
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩

theorem covered_le_one {f : ℝ → ℝ} (df : Density f) {I : Report} (ord : 0≤width I) :
    covered f I≤1 := by
  unfold covered mass
  rw [intervalIntegral.integral_of_le (sub_nonneg.mp ord),←df.2.2.2]
  exact setIntegral_le_integral df.2.2.1 (ae_of_all _ df.2.1)

theorem zero_of_miss {f : ℝ → ℝ} {I : Report} (ord : 0≤width I)
    (miss : ∀ x ∈ Ioc I.1 I.2, x ∉ support f) : covered f I=0 := by
  unfold covered mass
  rw [intervalIntegral.integral_of_le (sub_nonneg.mp ord)]
  exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => notMem_support.mp (miss x hx))

theorem weak_core {α M : ℝ} (ha : 0<α) (ha' : α<1) {k d : ℝ → ℝ} (dk : Density k)
    (dd : Density d) (sep : Apart M k d)
    (sparse : ∀ J, 0≤width J → width J≤M → (1-α)*covered d J≤α)
    {I : Report} (len : 0<width I) (size : width I≤M) (inc : support k⊆Ioc I.1 I.2) :
    Weak α (mixture k d (1-α)) I := by
  have zero {J : Report} (ord : 0≤width J) (w : width J≤M) {x : ℝ}
      (xJ : x∈Ioc J.1 J.2) (xk : x∈support k) : covered d J=0 := by
    apply zero_of_miss ord
    intro y yJ yd
    exact ((window_diameter J xJ yJ).trans w).not_gt (sep x xk y yd)
  have mem : (support k).Nonempty := by
    by_contra! empty
    have zz : ∀ x,k x=0 := by simpa [Set.eq_empty_iff_forall_notMem,Function.mem_support] using empty
    simpa [zz] using dk.2.2.2
  obtain ⟨x,hx⟩ := mem
  refine ⟨len,?_,?_⟩
  · rw [mix_covered dk.1.continuous dd.1.continuous,zero len.le size (inc hx) hx]
    have full : covered k I=1 := by
      unfold covered mass
      rw [intervalIntegral.integral_of_le (sub_nonneg.mp len.le),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => notMem_support.mp (fun h => hy (inc h))),
        dk.2.2.2]
    rw [full];ring
  · intro J ord sizeJ
    rw [mix_covered dk.1.continuous dd.1.continuous,show 1-(1-α)=α by ring]
    by_cases hit : ∃ z∈Ioc J.1 J.2, z∈support k
    · obtain ⟨z,hz,zk⟩ := hit
      rw [zero ord (sizeJ.trans size) hz zk,mul_zero,add_zero]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (covered_le_one dk ord) ha.le
    · push_neg at hit
      rw [zero_of_miss ord hit,mul_zero,zero_add]
      exact sparse J ord (sizeJ.trans size)

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open MeasureTheory Set Function ShortestInterval

theorem mix_density {f g : ℝ → ℝ} (hf : Density f) (hg : Density g)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) : Density (mixture f g t) := by
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1),fun x =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hf.2.1 x)) (mul_nonneg ht (hg.2.1 x)),
    (hf.2.2.1.const_mul _).add (hg.2.2.1.const_mul _),?_⟩
  unfold mixture
  rw [integral_add (hf.2.2.1.const_mul _) (hg.2.2.1.const_mul _),
    integral_const_mul,integral_const_mul,hf.2.2.2,hg.2.2.2]
  ring

theorem mix_apart {M : ℝ} {k d a : ℝ → ℝ} (hd : Apart M k d) (ha : Apart M k a)
    (w : ℝ) : Apart M k (mixture d a w) := by
  intro x xk y hy
  by_cases yd : y∈support d
  · exact hd x xk y yd
  · apply ha x xk y
    by_contra ya
    exact hy (by simp [mixture,notMem_support.mp yd,notMem_support.mp ya])

def gap (s : Report → ℝ → ℝ) (I J : Report) (f : ℝ → ℝ) := expScore s f I-expScore s f J

/-- Any compact test density far enough from a compact core has the same score-gap
mean as all other such remote tests, independently of their shapes. -/
theorem balance {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {I J : Report} (li : 0<width I) (lj : 0<width J) {k a : ℝ → ℝ}
    (dk : Density k) (ck : HasCompactSupport k) (da : Density a) (ca : HasCompactSupport a)
    (ki : support k⊆Ioc I.1 I.2) (kj : support k⊆Ioc J.1 J.2)
    (sep : Apart (max (width I) (width J)) k a) :
    α*gap s I J k+(1-α)*gap s I J a=0 := by
  let M := max (width I) (width J)
  have m0 : 0≤M := li.le.trans (le_max_left _ _)
  obtain ⟨d,dd,thin⟩ := diffuse (I.2+M+1) m0 (show 0<α/2 by linarith)
  have sd : Apart M k d := by
    intro x xk y yd
    have l := (ki xk).2
    have r : I.2+M+1<y := dd.2.2 yd
    rw [abs_of_nonpos (by linarith)];linarith
  let w := min (α/2) ((1:ℝ)/2)
  have wpos : 0<w := lt_min (by linarith) (by norm_num)
  have wsmall : w≤α/2 := min_le_left _ _
  have whalf : w≤1/2 := min_le_right _ _
  have linear (u : ℝ) (u0 : 0≤u) (uw : u≤w) :
      α*gap s I J k+(1-α)*((1-u)*gap s I J d+u*gap s I J a)=0 := by
    let tail := mixture d a u
    have u1 : u≤1 := by linarith
    have td : Density tail := mix_density dd.1 da u0 u1
    have tk : HasCompactSupport tail :=
      ((dd.2.1.mul_left (f:=fun _ => 1-u)).add (ca.mul_left (f:=fun _ => u)))
    have remote : Apart M k tail := mix_apart sd sep _
    have sparse (R : Report) (r0 : 0≤width R) (rm : width R≤M) :
        (1-α)*covered tail R≤α := by
      have d1 := thin R r0 rm
      have a1 := covered_le_one da r0
      have d2 := mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr u1)
      have a2 := mul_le_mul_of_nonneg_left a1 u0
      have bound : covered tail R≤α := by
        rw [show tail=mixture d a u from rfl,mix_covered dd.1.1.continuous da.1.continuous]
        nlinarith [mul_nonneg u0 ha.le]
      calc
        _ ≤ (1-α)*α := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr ha'.le)
        _ ≤ α := by nlinarith [sq_nonneg α]
    have wI := weak_core ha ha' dk td remote sparse li (le_max_left _ _) ki
    have wJ := weak_core ha ha' dk td remote sparse lj (le_max_right _ _) kj
    have kP : HasCompactSupport (mixture k tail (1-α)) :=
      (ck.mul_left (f:=fun _ => 1-(1-α))).add (tk.mul_left (f:=fun _ => 1-α))
    have tied := hs.2 _ (mix_density dk td (by linarith) (by linarith)) kP I J wI wJ
    have eval (R : Report) (rl : 0<width R) :
        expScore s (mixture k tail (1-α)) R = α*expScore s k R +
          (1-α)*((1-u)*expScore s d R+u*expScore s a R) := by
      have loc := score_locallyIntegrable ha ha' hs rl
      have ins (f : ℝ → ℝ) (df : Density f) (cf : HasCompactSupport f) :
          Integrable (fun x => s R x*f x) := by
        simpa only [smul_eq_mul,mul_comm] using loc.integrable_smul_left_of_hasCompactSupport df.1.continuous cf
      rw [mix_score (ins k dk ck) (ins tail td tk),show tail=mixture d a u from rfl,
        mix_score (ins d dd.1 dd.2.1) (ins a da ca),show 1-(1-α)=α by ring]
    rw [eval I li,eval J lj] at tied
    unfold gap
    linarith
  have base := linear 0 (by norm_num) wpos.le
  simp only [sub_zero,one_mul,zero_mul,add_zero] at base
  have joint := linear w wpos.le le_rfl
  have zz : (1-α)*w*(gap s I J a-gap s I J d)=0 := by linarith
  have eq := (mul_eq_zero.mp zz).resolve_left (mul_ne_zero (by linarith) wpos.ne')
  rwa [sub_eq_zero.mp eq]

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval IsUnifLocDoublingMeasure
open scoped Topology

theorem all_intervalIntegrable {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b := intervalIntegrable_iff.mpr
      ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem deriv_of_average {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {a v : ℝ}
    (h : Tendsto (fun s => ⨍ x in s, f x) ((vitaliFamily volume 1).filterAt a) (𝓝 v)) :
    HasDerivAt (fun y => mass f a y) v a := by
  have icc {x y : ℝ} : ∫ z in Ioc x y,f z=∫ z in Icc x y,f z := integral_Icc_eq_integral_Ioc.symm
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · apply (h.comp a.tendsto_Icc_vitaliFamily_left).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y≤a := (show y<a from hy).le
    simp [mass,slope,average,intervalIntegral.integral_of_ge hy',icc,neg_sub,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hy')]
    rw [show a-y= -(y-a) by ring,inv_neg,neg_mul]
  · apply (h.comp a.tendsto_Icc_vitaliFamily_right).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : a≤y := (show a<y from hy).le
    simp [mass,slope,average,intervalIntegral.integral_of_le hy',icc,hy',ENNReal.toReal_ofReal (sub_nonneg.mpr hy')]

/-- Almost every point works simultaneously for *all* bounded continuous weights. -/
theorem weighted_derivative {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    ∀ᵐ a : ℝ, ∀ (g : ℝ → ℝ), Continuous g → (∃ B, ∀ x, |g x|≤B) →
    HasDerivAt (fun y => mass (fun x => v x*g x) a y) (v a*g a) a := by
  let V := vitaliFamily (volume : Measure ℝ) 1
  filter_upwards [V.ae_tendsto_average_norm_sub hv] with a ha
  intro g cg bound
  obtain ⟨B,hB⟩ := bound
  let z (x : ℝ) := (v x-v a)*g x
  have vsub : LocallyIntegrable (fun x => v x-v a) volume :=
    hv.sub continuous_const.locallyIntegrable
  have hz : LocallyIntegrable z volume := vsub.mul_continuous cg
  have far : Tendsto (fun s => ⨍ x in s,z x) (V.filterAt a) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun s => B*(⨍ x in s, ‖v x-v a‖))
    · filter_upwards [V.eventually_filterAt_integrableOn a (show LocallyIntegrable (fun x => ‖v x-v a‖) volume from fun x => (vsub x).norm)] with s hint
      have h1 := norm_integral_le_integral_norm (μ:=volume.restrict s) z
      have h2 : (∫ x in s,‖z x‖)≤(∫ x in s,B*‖v x-v a‖) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hint.const_mul B)
        apply ae_of_all
        intro x
        dsimp [z];rw [abs_mul,mul_comm];exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
      rw [integral_const_mul] at h2
      simp only [setAverage_eq,Real.norm_eq_abs,smul_eq_mul,abs_mul,abs_inv,abs_of_nonneg measureReal_nonneg]
      calc
        _ ≤ (volume.real s)⁻¹*(B*∫ x in s,‖v x-v a‖) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = _ := by simp [Real.norm_eq_abs];ring
    · simpa using ha.const_mul B
  have zd := deriv_of_average hz far
  have d := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a a)
    cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have eq : (fun y => mass (fun x => v x*g x) a y) =
      (fun y => mass z a y + v a*mass g a y) := by
    funext y
    have point : (fun x => v x*g x)=(fun x => z x+v a*g x) := by
      funext x;dsimp [z];ring
    rw [point]; unfold mass
    rw [intervalIntegral.integral_add (all_intervalIntegrable hz a y)
      ((cg.intervalIntegrable a y).const_mul _),intervalIntegral.integral_const_mul]
  rw [eq]
  have D := zd.add (d.const_mul (v a))
  change HasDerivAt (fun y => mass z a y + v a * mass g a y) (0 + v a*g a) a at D
  rwa [zero_add] at D

/-- A differentiable exact-coverage path parameterized by its left endpoint. -/
theorem exact_curve {g : ℝ → ℝ} (cg : Continuous g) {a b α : ℝ} (gb : g b ≠ 0)
    (cov : mass g a b=α) :
    ∃ t : ℝ → ℝ, t a=b ∧ HasDerivAt t (g a/g b) a ∧
      ∀ᶠ x in 𝓝 a, mass g x (t x)=α := by
  let F := primitive g
  have der (x : ℝ) : HasStrictDerivAt F (g x) x := intervalIntegral.integral_hasStrictDerivAt_right
    (cg.intervalIntegrable 0 x) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  let inv := (der b).localInverse F (g b) b gb
  have val : F a+α=F b := by rw [mass_eq cg] at cov; change primitive g a+α=primitive g b; linarith
  have here : inv (F a+α)=b := val ▸ ((der b).eventually_left_inverse gb).self_of_nhds
  let t (x : ℝ) := inv (F x+α)
  refine ⟨t,here,?_,?_⟩
  · have outer : HasDerivAt inv (g b)⁻¹ (F a+α) := val ▸ ((der b).to_localInverse gb).hasDerivAt
    have d := outer.comp a ((der a).hasDerivAt.add_const α)
    change HasDerivAt t ((g b)⁻¹*g a) a at d
    rwa [div_eq_mul_inv,mul_comm]
  · have lim : Tendsto (fun x => F x+α) (𝓝 a) (𝓝 (F b)) :=
      val ▸ ((der a).hasDerivAt.add_const α).continuousAt.tendsto
    filter_upwards [lim.eventually ((der b).eventually_right_inverse gb)] with x hx
    rw [mass_eq cg]
    change F (inv (F x+α))-F x=α
    linarith

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory Function ShortestInterval Bornology Metric
open scoped Topology

def Box (l u : ℝ) := {I : Report | l<I.1 ∧ I.1<I.2 ∧ I.2<u}

theorem box_convex (l u : ℝ) : Convex ℝ (Box l u) := by
  intro I hi J hj a b ha hb sum
  obtain ⟨lI,oI,uI⟩ := hi
  obtain ⟨lJ,oJ,uJ⟩ := hj
  change l<a*I.1+b*J.1 ∧ a*I.1+b*J.1<a*I.2+b*J.2 ∧ a*I.2+b*J.2<u
  have strict (x y z t : ℝ) (hx : x<y) (hz : z<t) : a*x+b*z<a*y+b*t := by
    rcases eq_or_lt_of_le ha with e|p
    · have h : b=1 := by linarith
      simp [←e,h,hz]
    · linarith [mul_lt_mul_of_pos_left hx p,mul_le_mul_of_nonneg_left hz.le hb]
  refine ⟨?_,strict _ _ _ _ oI oJ,?_⟩
  · have h := strict _ _ _ _ lI lJ; nlinarith [congrArg (·*l) sum]
  · have h := strict _ _ _ _ uI uJ; nlinarith [congrArg (·*u) sum]

theorem remote_ref {u : ℝ → ℝ} (su : support u⊆Ioo (30:ℝ) 31)
    {I J : Report} (bi : I∈Box (-5) 5) (bj : J∈Box (-5) 5) {k : ℝ → ℝ}
    (ki : support k⊆Ioc I.1 I.2) : Apart (max (width I) (width J)) k u := by
  intro x xk y yu
  have hy := (su yu).1
  have hx := (ki xk).2
  have lI := bi.1;have uI := bi.2.2
  have lJ := bj.1;have uJ := bj.2.2
  rw [abs_of_nonpos (by linarith)]
  exact max_lt (by unfold width;linarith) (by unfold width;linarith)

theorem gap_integral {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {I J : Report} (li : 0<width I) (lj : 0<width J) {f : ℝ → ℝ} {U : Set ℝ} (pf : Patch f U) :
    (∫ x,f x*(s I x-s J x))=gap s I J f := by
  simp_rw [mul_sub]
  rw [integral_sub (patch_score_integrable (score_locallyIntegrable ha ha' hs li) pf)
    (patch_score_integrable (score_locallyIntegrable ha ha' hs lj) pf)]
  unfold gap expScore
  simp only [mul_comm]

theorem common_inside {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {I J : Report}
    (bi : I∈Box (-5) 5) (bj : J∈Box (-5) 5) :
    ∀ᵐ x, x∈Ioo (max I.1 J.1) (min I.2 J.2) →
      s I x-s J x=-(1-α)*gap s I J u/α := by
  have li : 0<width I := sub_pos.mpr bi.2.1
  have lj : 0<width J := sub_pos.mpr bj.2.1
  apply patch_test_constant isOpen_Ioo (isBounded_Ioo _ _)
    ((score_locallyIntegrable ha ha' hs li).sub (score_locallyIntegrable ha ha' hs lj))
  intro k pk
  have subI : support k⊆Ioc I.1 I.2 := fun x hx =>
    ⟨(le_max_left _ _).trans_lt (pk.2.2 hx).1,((pk.2.2 hx).2.le.trans (min_le_left _ _))⟩
  have subJ : support k⊆Ioc J.1 J.2 := fun x hx =>
    ⟨(le_max_right _ _).trans_lt (pk.2.2 hx).1,((pk.2.2 hx).2.le.trans (min_le_right _ _))⟩
  have bal := balance ha ha' hs li lj pk.1 pk.2.1 pu.1 pu.2.1 subI subJ
    (remote_ref pu.2.2 bi bj subI)
  change (∫ x,k x*(s I x-s J x))=_
  rw [gap_integral ha ha' hs li lj pk]
  apply (eq_div_iff ha.ne').2
  linarith

theorem far_core {l h : ℝ} {I : Report} (b : I∈Box l h) {a : ℝ → ℝ}
    (away : support a⊆Iic l ∨ support a⊆Ici h) :
    ∃ v w m : ℝ, I.1<v ∧ v<w ∧ w<I.2 ∧ width I<m ∧
      ∀ x∈Ioo v w, ∀ y∈support a, m < |x-y| := by
  obtain ⟨bl,br,bh⟩ := b
  rcases away with left|right
  · let z := max I.1 (l+width I)
    have zlt : z<I.2 := max_lt br (by unfold width;linarith)
    let v := (z+I.2)/2
    let w := (v+I.2)/2
    refine ⟨v,w,v-l,?_,?_,?_,?_,?_⟩
    · dsimp [v];linarith [le_max_left I.1 (l+width I)]
    · dsimp [w,v];linarith
    · dsimp [w,v];linarith
    · dsimp [v];linarith [le_max_right I.1 (l+width I)]
    · intro x hx y hy
      exact lt_of_lt_of_le (by linarith [hx.1,show y≤l from left hy] : v-l<x-y) (le_abs_self _)
  · let z := min I.2 (h-width I)
    have zlt : I.1<z := lt_min br (by unfold width;linarith)
    let w := (I.1+z)/2
    let v := (I.1+w)/2
    refine ⟨v,w,h-w,?_,?_,?_,?_,?_⟩
    · dsimp [v,w];linarith
    · dsimp [v,w];linarith
    · dsimp [w];linarith [min_le_left I.2 (h-width I)]
    · dsimp [w];linarith [min_le_right I.2 (h-width I)]
    · intro x hx y hy
      exact lt_of_lt_of_le (by linarith [hx.2,show h≤y from right hy] : h-w< -(x-y)) (neg_le_abs _)

/-- Agreement on an exterior test extends along the connected family of reports.
The kernel is locally constant on this convex set because a common core can be
chosen at the opposite end of each nearby pair of intervals. -/
theorem exterior_patch {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {l h : ℝ} (lo : -5≤l) (hi : h≤5)
    {a : ℝ → ℝ} (da : Density a) (ca : HasCompactSupport a)
    (away : support a⊆Iic l ∨ support a⊆Ici h)
    {I J : Report} (bI : I∈Box l h) (bJ : J∈Box l h) : gap s I J a=gap s I J u := by
  let D := Box l h
  let F (K : D) := expScore s a K.1-expScore s u K.1
  have within (K : D) : K.1∈Box (-5) 5 := ⟨lo.trans_lt K.2.1,K.2.2.1,K.2.2.2.trans_le hi⟩
  have lc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro K
    obtain ⟨v,w,m,kl,vw,kr,km,distant⟩ := far_core K.2 away
    obtain ⟨k,pk⟩ := patch_exists isOpen_Ioo (nonempty_Ioo.mpr vw)
    have kl' : ∀ᶠ A : D in 𝓝 K, A.1.1<v :=
      ((continuous_fst.comp continuous_subtype_val).continuousAt).eventually_lt continuousAt_const kl
    have kr' : ∀ᶠ A : D in 𝓝 K, w<A.1.2 :=
      continuousAt_const.eventually_lt ((continuous_snd.comp continuous_subtype_val).continuousAt) kr
    have km' : ∀ᶠ A : D in 𝓝 K, width A.1<m :=
      (((continuous_snd.sub continuous_fst).comp continuous_subtype_val).continuousAt).eventually_lt
        continuousAt_const km
    filter_upwards [kl',kr',km'] with A al ar am
    have ka : support k⊆Ioc A.1.1 A.1.2 := fun x hx =>
      ⟨al.trans (pk.2.2 hx).1,((pk.2.2 hx).2.trans ar).le⟩
    have kk : support k⊆Ioc K.1.1 K.1.2 := fun x hx =>
      ⟨kl.trans (pk.2.2 hx).1,((pk.2.2 hx).2.trans kr).le⟩
    have sep : Apart (max (width A.1) (width K.1)) k a := fun x xk y ya =>
      (max_lt am km).trans (distant x (pk.2.2 xk) y ya)
    have ba := balance ha ha' hs (sub_pos.mpr A.2.2.1) (sub_pos.mpr K.2.2.1)
      pk.1 pk.2.1 da ca ka kk sep
    have bu := balance ha ha' hs (sub_pos.mpr A.2.2.1) (sub_pos.mpr K.2.2.1)
      pk.1 pk.2.1 pu.1 pu.2.1 ka kk (remote_ref pu.2.2 (within A) (within K) ka)
    have eq : (1-α)*(gap s A.1 K.1 a-gap s A.1 K.1 u)=0 := by linarith
    have cancel := (mul_eq_zero.mp eq).resolve_left (by linarith)
    unfold F; unfold gap at cancel; linarith
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp (box_convex l h).isPreconnected
  have eq := lc.apply_eq_of_preconnectedSpace (⟨I,bI⟩ : D) (⟨J,bJ⟩ : D)
  dsimp [F] at eq
  unfold gap;linarith

/-- The two common exterior rays may be unbounded. Rational test intervals provide
a common full-measure set for the given pair of reports. -/
theorem common_outside {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {I J : Report}
    (bi : I∈Box (-5) 5) (bj : J∈Box (-5) 5) :
    ∀ᵐ x, (x<min I.1 J.1 ∨ max I.2 J.2<x) → s I x-s J x=gap s I J u := by
  have li : 0<width I := sub_pos.mpr bi.2.1
  have lj : 0<width J := sub_pos.mpr bj.2.1
  have every (q r : ℚ) (pos : (r:ℝ)<min I.1 J.1 ∨ max I.2 J.2<(q:ℝ)) :
      ∀ᵐ x : ℝ, x∈Ioo (q:ℝ) (r:ℝ) → s I x-s J x=gap s I J u := by
    apply patch_test_constant isOpen_Ioo (isBounded_Ioo _ _)
      ((score_locallyIntegrable ha ha' hs li).sub (score_locallyIntegrable ha ha' hs lj))
    intro a pa
    change (∫ x,a x*(s I x-s J x))=_
    rw [gap_integral ha ha' hs li lj pa]
    rcases pos with left|right
    · apply exterior_patch ha ha' hs pu (le_max_left (-5) (r:ℝ)) (le_refl 5) pa.1 pa.2.1
        (Or.inl fun x hx => (pa.2.2 hx).2.le.trans (le_max_right _ _))
      · exact ⟨max_lt bi.1 (left.trans_le (min_le_left _ _)),bi.2⟩
      · exact ⟨max_lt bj.1 (left.trans_le (min_le_right _ _)),bj.2⟩
    · apply exterior_patch ha ha' hs pu (le_refl (-5)) (min_le_left 5 (q:ℝ)) pa.1 pa.2.1
        (Or.inr fun x hx => (min_le_right _ _).trans (pa.2.2 hx).1.le)
      · exact ⟨bi.1,bi.2.1,lt_min bi.2.2 ((le_max_left _ _).trans_lt right)⟩
      · exact ⟨bj.1,bj.2.1,lt_min bj.2.2 ((le_max_right _ _).trans_lt right)⟩
  have all : ∀ᵐ x : ℝ,∀ q r : ℚ, ((r:ℝ)<min I.1 J.1 ∨ max I.2 J.2<(q:ℝ)) →
      x∈Ioo (q:ℝ) (r:ℝ) → s I x-s J x=gap s I J u := by
    apply ae_all_iff.mpr; intro q;apply ae_all_iff.mpr;intro r
    by_cases p : (r:ℝ)<min I.1 J.1 ∨ max I.2 J.2<(q:ℝ)
    · simpa only [p,true_implies] using every q r p
    · exact ae_of_all _ fun _ h => (p h).elim
  filter_upwards [all] with x hx side
  rcases side with left|right
  · obtain ⟨q,hq⟩ := exists_rat_lt x
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn left
    exact hx q r (Or.inl hr') ⟨hq,hr⟩
  · obtain ⟨r,hr⟩ := exists_rat_gt x
    obtain ⟨q,hq',hq⟩ := exists_rat_btwn right
    exact hx q r (Or.inr hq') ⟨hq,hr⟩

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped Topology

def adjusted (s : Report → ℝ → ℝ) (u : ℝ → ℝ) (α : ℝ) (I : Report) (x : ℝ) :=
  s I x-expScore s u I+
    (Ioc I.1 I.2).indicator (fun _ => expScore s u I / α) x

def inside (s : Report → ℝ → ℝ) (u : ℝ → ℝ) (α x : ℝ) :=
  s (-2,2) x-expScore s u (-2,2)+expScore s u (-2,2)/α

def leftCost (s : Report → ℝ → ℝ) (u : ℝ → ℝ) (α x : ℝ) :=
  s (2,3) x-expScore s u (2,3)-inside s u α x

def rightCost (s : Report → ℝ → ℝ) (u : ℝ → ℝ) (α x : ℝ) :=
  s (-3,-2) x-expScore s u (-3,-2)-inside s u α x

def strips (L R : ℝ → ℝ) (I : Report) (x : ℝ) :=
  (Ioc (-2) I.1).indicator L x + (Ioc I.2 2).indicator R x

theorem cost_local {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    (u : ℝ → ℝ) : LocallyIntegrable (leftCost s u α) volume ∧
    LocallyIntegrable (rightCost s u α) volume := by
  have sc (I : Report) (ord : 0<width I) : LocallyIntegrable (fun x => s I x-expScore s u I) volume :=
    (score_locallyIntegrable ha ha' hs ord).sub continuous_const.locallyIntegrable
  have mid : LocallyIntegrable (inside s u α) volume :=
    (sc (-2,2) (by norm_num [width])).add continuous_const.locallyIntegrable
  exact ⟨(sc (2,3) (by norm_num [width])).sub mid,(sc (-3,-2) (by norm_num [width])).sub mid⟩

theorem on_window {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {I : Report} (b : I∈Box (-1) 1) :
    ∀ᵐ x, x∈Ioo (-1:ℝ) 1 → adjusted s u α I x=
      inside s u α x+strips (leftCost s u α) (rightCost s u α) I x := by
  have big : I∈Box (-5) 5 := ⟨by linarith [b.1],b.2.1,by linarith [b.2.2]⟩
  have inn := common_inside ha ha' hs pu big (J:=(-2,2)) (by norm_num [Box])
  have ls := common_outside ha ha' hs pu big (J:=(2,3)) (by norm_num [Box])
  have rs := common_outside ha ha' hs pu big (J:=(-3,-2)) (by norm_num [Box])
  filter_upwards [inn,ls,rs,volume.ae_ne I.1,volume.ae_ne I.2] with x m l r na nb hx
  obtain ⟨ox,tx⟩ := hx
  rcases lt_or_gt_of_ne na with xa|ax
  · have eq := l (Or.inl (lt_min xa (by change x<2;linarith)))
    have ai : x∉Ioc I.1 I.2 := fun h => (xa.trans h.1).false
    have inl : x∈Ioc (-2) I.1 := ⟨by linarith,xa.le⟩
    have nr : x∉Ioc I.2 2 := fun h => (xa.trans (b.2.1.trans h.1)).false
    simp only [adjusted,strips,indicator_of_notMem ai,indicator_of_mem inl,indicator_of_notMem nr,
      leftCost,add_zero]
    unfold gap at eq;linarith
  · rcases lt_or_gt_of_ne nb with xb|bx
    · have eq := m ⟨max_lt ax (by change -2<x;linarith),lt_min xb (by change x<2;linarith)⟩
      have nl : x∉Ioc (-2) I.1 := fun h => ax.not_ge h.2
      have nr : x∉Ioc I.2 2 := fun h => (xb.trans h.1).false
      simp only [adjusted,strips,indicator_of_mem (⟨ax,xb.le⟩ : x∈Ioc I.1 I.2),
        indicator_of_notMem nl,indicator_of_notMem nr,add_zero,inside]
      simp only [Set.indicator,if_pos (show x∈Ioc I.1 I.2 from ⟨ax,xb.le⟩)]
      unfold gap at eq
      field_simp [ha.ne'] at eq ⊢
      linarith
    · have eq := r (Or.inr (max_lt bx (by change -2<x;linarith)))
      have ai : x∉Ioc I.1 I.2 := fun h => bx.not_ge h.2
      have nl : x∉Ioc (-2) I.1 := fun h => (b.2.1.trans bx).not_ge h.2
      have ir : x∈Ioc I.2 2 := ⟨bx,by linarith⟩
      simp only [adjusted,strips,indicator_of_notMem ai,indicator_of_notMem nl,indicator_of_mem ir,
        rightCost,zero_add,add_zero]
      unfold gap at eq;linarith

theorem gap_eq_strips {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {I J : Report} (bi : I∈Box (-1) 1)
    (bj : J∈Box (-1) 1) :
    (fun x => adjusted s u α I x-adjusted s u α J x) =ᵐ[volume]
      (fun x => strips (leftCost s u α) (rightCost s u α) I x-
        strips (leftCost s u α) (rightCost s u α) J x) := by
  have big {K : Report} (b : K∈Box (-1) 1) : K∈Box (-5) 5 :=
    ⟨by linarith [b.1],b.2.1,by linarith [b.2.2]⟩
  filter_upwards [on_window ha ha' hs pu bi,on_window ha ha' hs pu bj,
    common_outside ha ha' hs pu (big bi) (big bj),volume.ae_ne (1:ℝ)] with x ai aj ext notOne
  by_cases hx : x∈Ioo (-1:ℝ) 1
  · rw [ai hx,aj hx];ring
  have same {K : Report} (b : K∈Box (-1) 1) :
      x∉Ioc K.1 K.2 ∧ (x∈Ioc (-2) K.1 ↔ x∈Ioc (-2) (-1)) ∧
        (x∈Ioc K.2 2 ↔ x∈Ioc (1:ℝ) 2) := by
    have e := b.2.1; have l := b.1; have r := b.2.2
    change ¬(-1<x ∧ x<1) at hx
    change ¬(K.1<x ∧ x≤K.2) ∧ ((-2<x ∧ x≤K.1) ↔ -2<x ∧ x≤ -1) ∧
      ((K.2<x ∧ x≤2) ↔ 1<x ∧ x≤2)
    by_cases xa : x≤ -1
    · constructor
      · rintro ⟨p,_⟩;linarith
      · constructor <;> constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
    · have ey : 1<x := (le_of_not_gt fun h => hx ⟨lt_of_not_ge xa,h⟩).lt_of_ne (Ne.symm notOne)
      constructor
      · rintro ⟨_,q⟩;linarith
      · constructor <;> constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  have side : x<min I.1 J.1 ∨ max I.2 J.2<x := by
    by_cases h : x≤ -1
    · exact Or.inl (lt_min (h.trans_lt bi.1) (h.trans_lt bj.1))
    · have x1 : 1≤x := le_of_not_gt fun t => hx ⟨lt_of_not_ge h,t⟩
      exact Or.inr (max_lt (bi.2.2.trans_le x1) (bj.2.2.trans_le x1))
  have eq := ext side
  obtain ⟨ni,fl,fr⟩ := same bi
  obtain ⟨nj,gl,gr⟩ := same bj
  simp only [adjusted,indicator_of_notMem ni,indicator_of_notMem nj,add_zero,strips,
    Set.indicator,if_neg ni,if_neg nj,fl,fr,gl,gr]
  unfold gap at eq;linarith

theorem adjusted_expectation {s : Report → ℝ → ℝ} {α : ℝ} (ha : 0<α) (u : ℝ → ℝ)
    {g : ℝ → ℝ} (dg : Density g) {I : Report} (ord : 0≤width I) (cov : covered g I=α)
    (sgi : Integrable (fun x => s I x*g x)) :
    Integrable (fun x => adjusted s u α I x*g x) ∧
      (∫ x,adjusted s u α I x*g x)=expScore s g I := by
  let z := expScore s u I
  let E := Ioc I.1 I.2
  have eq : (fun x => adjusted s u α I x*g x) =
    fun x => (s I x*g x-z*g x) + E.indicator (fun y => (z/α)*g y) x := by
    funext x
    by_cases h : x∈E
    · simp only [adjusted,show Ioc I.1 I.2=E from rfl,indicator_of_mem h,z,add_mul,sub_mul]
    · simp only [adjusted,show Ioc I.1 I.2=E from rfl,indicator_of_notMem h,z,add_zero,sub_mul]
  have i1 : Integrable (fun x => s I x*g x-z*g x) := sgi.sub (dg.2.2.1.const_mul z)
  have i2 := (dg.2.2.1.const_mul (z/α)).indicator (s:=E) measurableSet_Ioc
  rw [eq]
  refine ⟨i1.add i2,?_⟩
  rw [integral_add i1 i2,integral_sub sgi (dg.2.2.1.const_mul _),
    integral_indicator measurableSet_Ioc,integral_const_mul,integral_const_mul,dg.2.2.2]
  change (expScore s g I-z*1)+(z/α)*(∫ x in E,g x)=expScore s g I
  have eq' : (∫ x in E,g x)=α := by
    simpa only [covered,mass,intervalIntegral.integral_of_le (sub_nonneg.mp ord),E] using cov
  rw [eq',div_mul_cancel₀ z ha.ne'];ring

theorem strips_expectation {g L R : ℝ → ℝ} (cg : Continuous g)
    (ll : LocallyIntegrable L volume) (lr : LocallyIntegrable R volume)
    {I : Report} (b : I∈Box (-1) 1) :
    Integrable (fun x => strips L R I x*g x) ∧
    (∫ x,strips L R I x*g x)=mass (fun x => L x*g x) (-2) I.1 +mass (fun x => R x*g x) I.2 2 := by
  let f (x : ℝ) := L x*g x
  let h (x : ℝ) := R x*g x
  have eq : (fun x => strips L R I x*g x) = fun x =>
    (Ioc (-2) I.1).indicator f x+(Ioc I.2 2).indicator h x := by
    funext x
    simp only [strips,add_mul,f,h,Set.indicator_mul_left]
  rw [eq]
  have order1 : -2≤I.1 := by linarith [b.1]
  have order2 : I.2≤2 := by linarith [b.2.2]
  have inf := ((ll.mul_continuous cg).integrableOn_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=I.1))).mono_set
    (Ioc_subset_Icc_self)
  have inh := ((lr.mul_continuous cg).integrableOn_isCompact (isCompact_Icc (a:=I.2) (b:=(2:ℝ)))).mono_set
    (Ioc_subset_Icc_self)
  have i1 : Integrable ((Ioc (-2) I.1).indicator f) := (integrable_indicator_iff measurableSet_Ioc).2 inf
  have i2 : Integrable ((Ioc I.2 2).indicator h) := (integrable_indicator_iff measurableSet_Ioc).2 inh
  refine ⟨i1.add i2,?_⟩
  rw [integral_add i1 i2,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
  unfold mass
  rw [intervalIntegral.integral_of_le order1,intervalIntegral.integral_of_le order2]

theorem score_difference {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {g : ℝ → ℝ} (dg : Density g) {I J : Report}
    (bi : I∈Box (-1) 1) (bj : J∈Box (-1) 1) (ci : covered g I=α) (cj : covered g J=α)
    (ii : Integrable (fun x => s I x*g x)) (ij : Integrable (fun x => s J x*g x)) :
    expScore s g J-expScore s g I =
      mass (fun x => leftCost s u α x*g x) I.1 J.1 -mass (fun x => rightCost s u α x*g x) I.2 J.2 := by
  obtain ⟨ill,ilr⟩ := cost_local ha ha' hs u
  let L := leftCost s u α
  let R := rightCost s u α
  have ais := adjusted_expectation ha u dg (sub_nonneg.mpr bi.2.1.le) ci ii
  have ajs := adjusted_expectation ha u dg (sub_nonneg.mpr bj.2.1.le) cj ij
  have si := strips_expectation dg.1.continuous ill ilr bi
  have sj := strips_expectation dg.1.continuous ill ilr bj
  have eq := gap_eq_strips ha ha' hs pu bj bi
  have eq' : (∫ x,adjusted s u α J x*g x-adjusted s u α I x*g x)=
      ∫ x,strips L R J x*g x-strips L R I x*g x := by
    apply integral_congr_ae
    filter_upwards [eq] with x h
    change adjusted s u α J x-adjusted s u α I x=strips L R J x-strips L R I x at h
    rw [←sub_mul,←sub_mul,h]
  rw [integral_sub ajs.1 ais.1,ajs.2,ais.2,integral_sub sj.1 si.1,sj.2,si.2] at eq'
  have l := intervalIntegral.integral_add_adjacent_intervals (all_intervalIntegrable (ill.mul_continuous dg.1.continuous) (-2) I.1)
    (all_intervalIntegrable (ill.mul_continuous dg.1.continuous) I.1 J.1)
  have r := intervalIntegral.integral_add_adjacent_intervals (all_intervalIntegrable (ilr.mul_continuous dg.1.continuous) I.2 J.2)
    (all_intervalIntegrable (ilr.mul_continuous dg.1.continuous) J.2 2)
  unfold mass at eq' ⊢
  linarith

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped Topology

def Regular (v : ℝ → ℝ) (a : ℝ) := ∀ g : ℝ → ℝ, Continuous g → (∃ B, ∀ x, |g x|≤B) →
  HasDerivAt (fun y => mass (fun x => v x*g x) a y) (v a*g a) a

theorem gaussian_bound {p : ℝ} (hp : 0<p) (q : ℝ) : ∃ B,∀ x, |affineNormal p q x|≤B := by
  refine ⟨p*scale,fun x => ?_⟩
  rw [abs_of_pos ((affineNormal_positive hp q).2 x),affineNormal,normal_formula]
  have e := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p*x+q)] : -((p*x+q)^2)/2≤0)
  nlinarith [mul_le_mul_of_nonneg_left e (mul_nonneg hp.le scale_pos.le)]

theorem improvement {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {a b : ℝ} (bi : (a,b)∈Box (-1) 1)
    {g : ℝ → ℝ} (den : PositiveDensity g) (truth : Truth α g (a,b)) (score : Optimum s g (a,b)) :
    ∃ t : ℝ → ℝ, t a=b ∧ HasDerivAt t (g a/g b) a ∧
      ∀ᶠ x in 𝓝 a, covered g (x,t x)=α ∧ (x≠a →
        mass (fun y => leftCost s u α y*g y) a x-mass (fun y => rightCost s u α y*g y) b (t x)>0) := by
  obtain ⟨t,val,dt,equal⟩ := exact_curve den.1.1.continuous (den.2 b).ne' truth.2.1
  have C := dt.continuousAt
  have nt : ∀ᶠ x in 𝓝 a, t x<1 := C.eventually_lt continuousAt_const (val ▸ bi.2.2)
  have st : ∀ᶠ x in 𝓝 a, x<t x := continuousAt_id.eventually_lt C (val ▸ bi.2.1)
  refine ⟨t,val,dt,?_⟩
  filter_upwards [equal,nt,st,eventually_gt_nhds bi.1] with x cov hi lt lo
  refine ⟨cov,?_⟩
  intro ne
  have bx : (x,t x)∈Box (-1) 1 := ⟨lo,lt,hi⟩
  have diff : (x,t x) ≠ (a,b) := fun eq => ne (congrArg Prod.fst eq)
  have sj := score (x,t x) (sub_pos.mpr lt)
  have eq := score_difference ha ha' hs pu den.1 bi bx truth.2.1 cov (score _ truth.1).1 sj.1
  change expScore s g (x,t x)-expScore s g (a,b)=_ at eq
  rw [←eq]
  exact sub_pos.mpr (sj.2 diff)

theorem same_regular {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) {a b : ℝ} (bi : (a,b)∈Box (-1) 1)
    (la : Regular (leftCost s u α) a) (rb : Regular (rightCost s u α) b) :
    leftCost s u α a=rightCost s u α b := by
  obtain ⟨p,q,hp,truth⟩ := pin ha ha' (a,b) (sub_pos.mpr bi.2.1)
  let g := affineNormal p q
  have den : PositiveDensity g := affineNormal_positive hp q
  obtain ⟨t,val,dt,imp⟩ := improvement ha ha' hs pu bi den truth (hs.1 p q hp (a,b) truth)
  let F (x : ℝ) := mass (fun y => leftCost s u α y*g y) a x -
    mass (fun y => rightCost s u α y*g y) b (t x)
  have zero : F a=0 := by simp [F,val,mass]
  have min : IsLocalMin F a := by
    filter_upwards [imp] with x hx
    by_cases ne : x=a
    · rw [ne]
    · rw [zero];exact (hx.2 ne).le
  have dl := la g den.1.1.continuous (gaussian_bound hp q)
  have dr := rb g den.1.1.continuous (gaussian_bound hp q)
  have rb' : HasDerivAt (fun y => mass (fun x => rightCost s u α x*g x) b y)
      (rightCost s u α b*g b) (t a) := val ▸ dr
  have d := dl.sub (rb'.comp a dt)
  change HasDerivAt F (leftCost s u α a*g a-(rightCost s u α b*g b)*(g a/g b)) a at d
  have e := min.deriv_eq_zero
  rw [d.deriv] at e
  field_simp [(den.2 b).ne'] at e
  exact (mul_right_inj' (den.2 a).ne').mp (by nlinarith [e, (den.2 b)] )

theorem constant_windows {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : Basis α s)
    {u : ℝ → ℝ} (pu : Patch u (Ioo 30 31)) :
    ∃ c : ℝ, (∀ᵐ x, x∈Ioo (-1:ℝ) (-(1/4)) → leftCost s u α x=c) ∧
      ∀ᵐ x, x∈Ioo (1/4:ℝ) 1 → rightCost s u α x=c := by
  obtain ⟨ll,lr⟩ := cost_local ha ha' hs u
  have al : ∀ᵐ x : ℝ, Regular (leftCost s u α) x := weighted_derivative ll
  have ar : ∀ᵐ x : ℝ, Regular (rightCost s u α) x := weighted_derivative lr
  have el := (Measure.measure_pos_of_nonempty_interior (μ:=volume) (s:=Ioo (-1:ℝ) (-(1/4)))
    (by rw [isOpen_Ioo.interior_eq];exact nonempty_Ioo.mpr (by norm_num)))
  have er := (Measure.measure_pos_of_nonempty_interior (μ:=volume) (s:=Ioo (1/4:ℝ) 1)
    (by rw [isOpen_Ioo.interior_eq];exact nonempty_Ioo.mpr (by norm_num)))
  obtain ⟨a,mem,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae el.ne' (al.filter_mono (ae_mono Measure.restrict_le_self))
  obtain ⟨b,bem,better⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae er.ne' (ar.filter_mono (ae_mono Measure.restrict_le_self))
  have box {x y : ℝ} (hx : x∈Ioo (-1:ℝ) (-(1/4))) (hy : y∈Ioo (1/4:ℝ) 1) :
      (x,y)∈Box (-1) 1 := ⟨hx.1,by linarith [hx.2,hy.1],hy.2⟩
  refine ⟨rightCost s u α b,?_,?_⟩
  · filter_upwards [al] with x hx loc
    exact same_regular ha ha' hs pu (box loc bem) hx better
  · filter_upwards [ar] with y hy loc
    exact (same_regular ha ha' hs pu (box mem loc) good hy).symm.trans
      (same_regular ha ha' hs pu (box mem bem) good better)

theorem constant_mass {f g : ℝ → ℝ} {l h c a b : ℝ} (eq : ∀ᵐ x, x∈Ioo l h → f x=c)
    (ha : a∈Ioo l h) (hb : b∈Ioo l h) :
    mass (fun x => f x*g x) a b=c*mass g a b := by
  unfold mass
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [eq] with x hx mem
  rw [hx ⟨(lt_min ha.1 hb.1).trans mem.1,(mem.2).trans_lt (max_lt ha.2 hb.2)⟩]

/-- A finite-expectation score cannot strictly elicit the shortest interval across
strictly positive smooth densities with a unique truthful report. -/
theorem no_comparison_basis {α : ℝ} (ha : 0<α) (ha' : α<1) (s : Report → ℝ → ℝ) : ¬Basis α s := by
  intro hs
  obtain ⟨u,pu⟩ := patch_exists isOpen_Ioo (nonempty_Ioo.mpr (by norm_num : (30:ℝ)<31))
  obtain ⟨c,lc,rc⟩ := constant_windows ha ha' hs pu
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  have wa : a∈Ioo (-1:ℝ) (-(1/4)) := by norm_num [a,mem_Ioo]
  have wb : b∈Ioo (1/4:ℝ) 1 := by norm_num [b,mem_Ioo]
  have bi : (a,b)∈Box (-1) 1 := by norm_num [a,b,Box]
  obtain ⟨p,q,hp,truth⟩ := pin ha ha' (a,b) (sub_pos.mpr bi.2.1)
  let g := affineNormal p q
  have den : PositiveDensity g := affineNormal_positive hp q
  obtain ⟨t,val,dt,imp⟩ := improvement ha ha' hs pu bi den truth (hs.1 p q hp (a,b) truth)
  have bt : ∀ᶠ x in 𝓝 a,t x∈Ioo (1/4:ℝ) 1 := dt.continuousAt (isOpen_Ioo.mem_nhds (val ▸ wb))
  obtain ⟨x,hx,hxa⟩ := ((((imp.and (isOpen_Ioo.mem_nhds wa)).and bt).filter_mono
    (show 𝓝[>] a ≤ 𝓝 a from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨⟨⟨cov,strict⟩,wa'⟩,wb'⟩ := hx
  have lt := strict ((show a<x from hxa).ne')
  rw [constant_mass lc wa wa',constant_mass rc wb wb'] at lt
  change mass g x (t x)=α at cov
  have orig := truth.2.1
  change mass g a b=α at orig
  rw [mass_eq den.1.1.continuous] at orig cov
  rw [mass_eq den.1.1.continuous,mass_eq den.1.1.continuous] at lt
  nlinarith [congrArg (c*·) (orig.trans cov.symm)]

theorem no_smooth_score {α : ℝ} (ha : 0<α) (ha' : α<1) (s : Report → ℝ → ℝ) : ¬Proper α s :=
  fun hs => no_comparison_basis ha ha' s (smooth_basis ha ha' hs)

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped BigOperators Topology ContDiff

/-- A finite convex combination of Gaussians of positive variance, expressed as
pullbacks of the standard density by increasing affine maps. -/
def FiniteGaussian (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ w p q : Fin n → ℝ, (∀ i, 0≤w i) ∧ (∀ i, 0<p i) ∧ (∑ i,w i)=1 ∧
    ∀ x, f x=∑ i,w i*affineNormal (p i) (q i) x

theorem finiteGaussians_of_family {ι : Type} [Fintype ι] (w p q : ι → ℝ) (nn : ∀ i,0≤w i)
    (pp : ∀ i,0<p i) (one : (∑ i,w i)=1) :
    FiniteGaussian (fun x => ∑ i,w i*affineNormal (p i) (q i) x) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,w ∘ e,p ∘ e,q ∘ e,fun i => nn _,fun i => pp _,?_,?_⟩
  · simpa only [Function.comp_apply,e.sum_comp w] using one
  · intro x
    exact (e.sum_comp (fun i => w i*affineNormal (p i) (q i) x)).symm

theorem finiteGaussian_single {p : ℝ} (hp : 0<p) (q : ℝ) : FiniteGaussian (affineNormal p q) :=
  ⟨1,fun _ => 1,fun _ => p,fun _ => q,fun _ => zero_le_one,fun _ => hp,by simp,by simp⟩

theorem finiteGaussian_affine {f : ℝ → ℝ} (hf : FiniteGaussian f) {s : ℝ} (hs : 0<s) (t : ℝ) :
    FiniteGaussian (fun x => s*f (s*x+t)) := by
  obtain ⟨n,w,p,q,nn,pp,one,eq⟩ := hf
  refine ⟨n,w,fun i => p i*s,fun i => p i*t+q i,nn,fun i => mul_pos (pp i) hs,one,?_⟩
  intro x
  dsimp only
  rw [eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold affineNormal
  rw [show p i*(s*x+t)+q i=p i*s*x+(p i*t+q i) by ring];ring

theorem finiteGaussian_mix {f g : ℝ → ℝ} (hf : FiniteGaussian f) (hg : FiniteGaussian g)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) : FiniteGaussian (mixture f g t) := by
  obtain ⟨n,w,p,q,nn,pp,one,ef⟩ := hf
  obtain ⟨m,v,r,s,nv,pr,two,eg⟩ := hg
  let a : (Fin n ⊕ Fin m) → ℝ := Sum.elim (fun i => (1-t)*w i) (fun i => t*v i)
  let b : (Fin n ⊕ Fin m) → ℝ := Sum.elim p r
  let c : (Fin n ⊕ Fin m) → ℝ := Sum.elim q s
  have pos : ∀ i,0≤a i := by
    rintro (i|i)
    · exact mul_nonneg (sub_nonneg.mpr ht') (nn i)
    · exact mul_nonneg ht (nv i)
  have coeff : (∑ i,a i)=1 := by
    rw [Fintype.sum_sum_type]
    simp only [a,Sum.elim_inl,Sum.elim_inr,←Finset.mul_sum,one,two];ring
  have he := finiteGaussians_of_family a b c pos (by rintro (i|i);exact pp i;exact pr i) coeff
  convert he using 1
  funext x
  rw [Fintype.sum_sum_type,mixture,ef,eg,Finset.mul_sum,Finset.mul_sum]
  simp only [a,b,c,Sum.elim_inl,Sum.elim_inr,mul_assoc]

theorem normal_derivative (x : ℝ) : HasDerivAt normal (-x*normal x) x := by
  have d := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul scale
  rw [show normal=(fun y => scale * Real.exp (-(y^2)/2)) from funext normal_formula]
  convert d using 1 <;> simp <;> ring

theorem normal_lipschitz : LipschitzWith ⟨scale,scale_pos.le⟩ normal := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (normal_derivative x).differentiableAt)
  intro x
  change |deriv normal x|≤scale
  rw [(normal_derivative x).deriv,abs_mul,abs_neg,abs_of_pos (normal_model.2.1 _),normal_formula,
    show -(x^2)/2= -(x^2/2) by ring,Real.exp_neg]
  have le : |x|≤Real.exp (x^2/2) := by
    have n := Real.add_one_le_exp (x^2/2)
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; nlinarith [sq_nonneg (x-1)]
    · rw [abs_of_nonpos hx];nlinarith [sq_nonneg (x+1)]
  have bound : |x|/Real.exp (x^2/2)≤1 := (div_le_one (Real.exp_pos _)).2 le
  calc
    _ = scale*(|x|/Real.exp (x^2/2)) := by ring
    _ ≤ scale*1 := mul_le_mul_of_nonneg_left bound scale_pos.le
    _ = _ := mul_one _

def kernel (p z x : ℝ) := affineNormal p (-p*z) x

theorem kernel_lipschitz {p : ℝ} (hp : 0<p) (x y z : ℝ) :
    |kernel p y x-kernel p z x| ≤ (p^2*scale)*|y-z| := by
  have h := normal_lipschitz.dist_le_mul (p*x+ -p*y) (p*x+ -p*z)
  simp only [Real.dist_eq] at h
  rw [show p*x + -p*y - (p*x+ -p*z)= -p*(y-z) by ring,abs_mul,abs_neg,abs_of_pos hp] at h
  change _ ≤ scale * (p*|y-z|) at h
  unfold kernel affineNormal
  rw [←mul_sub,abs_mul,abs_of_pos hp]
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- A single Gaussian envelope works for every kernel of inverse bandwidth at least
one whose center lies in a fixed compact set, outside a larger compact set. -/
theorem kernel_tail {p R x z : ℝ} (hp : 1≤p) (R0 : 0≤R) (hz : |z|≤R) (far : 2*(R+1)≤|x|) :
    kernel p z x ≤ scale*Real.exp (-(x^2)/16) := by
  have big : |x|/2≤|x-z| := by
    have h := abs_add_le (x-z) z
    rw [sub_add_cancel] at h; linarith
  have z1 : 1≤|x-z| := by linarith
  have z2 : (x-z)^2≥1 := by nlinarith [sq_abs (x-z),sq_nonneg (|x-z|-1)]
  have px := Real.add_one_le_exp (p^2/4)
  have pexp : p ≤ Real.exp (p^2/4) := by nlinarith [sq_nonneg (p-2)]
  have h2 : x^2≤4*(x-z)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0≤|x-z|+|x|/2 by positivity),
      sq_abs (x-z),sq_abs x]
  have exponent : p^2/4 - (p*x+ -p*z)^2/2 ≤ -(x^2)/16 := by
    nlinarith [mul_nonneg (show 0≤p^2-1 by nlinarith [sq_nonneg (p-1)]) (show 0≤(x-z)^2 by positivity),
      mul_nonneg (show 0≤p^2-1 by nlinarith [sq_nonneg (p-1)]) (sub_nonneg.mpr z2)]
  unfold kernel affineNormal
  rw [normal_formula]
  calc
    _ = scale*(p*Real.exp (-((p*x+ -p*z)^2)/2)) := by ring
    _ ≤ scale*(Real.exp (p^2/4)*Real.exp (-((p*x+ -p*z)^2)/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pexp (Real.exp_pos _).le) scale_pos.le
    _ ≤ _ := by rw [←Real.exp_add];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [exponent])) scale_pos.le

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval Function
open scoped Topology BigOperators
local infixr:25 " →ₛ " => SimpleFunc

theorem quantize {P : ℝ → ℝ} (den : Density P) {R : ℝ} (rp : 0≤R)
    (inR : support P⊆Icc (-R) R) {ε : ℝ} (ep : 0<ε) :
    ∃ A : ℝ →ₛ Icc (-R) R, (∫ y,P y*|y-(A y:ℝ)|)<ε := by
  let clip := projIcc (-R) R (by linarith)
  have cc : Continuous clip := continuous_projIcc
  let A := cc.stronglyMeasurable.approx
  have conv (y : ℝ) : Tendsto (fun n : ℕ => (A n y:ℝ)) atTop (𝓝 (clip y:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (cc.stronglyMeasurable.tendsto_approx y)
  have lim := tendsto_integral_of_dominated_convergence (F:=fun n y => P y*|y-(A n y:ℝ)|)
    (f:=fun _ : ℝ => (0:ℝ)) (fun y => P y*(2*R)) (fun n => by
      apply den.1.continuous.aestronglyMeasurable.mul
      exact (continuous_abs.measurable.comp (measurable_id.sub (continuous_subtype_val.measurable.comp (A n).measurable))).aestronglyMeasurable)
    (den.2.2.1.mul_const _) (fun n => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (den.2.1 y)]
      by_cases hy : P y=0
      · simp [hy]
      have h := inR hy
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h.1,(A n y).2.2],
        by linarith [h.2,(A n y).2.1]⟩) (den.2.1 y)) (ae_of_all _ fun y => by
        by_cases hy : P y=0
        · simp [hy]
        have yy : (clip y:ℝ)=y := by dsimp [clip];rw [projIcc_of_mem (by linarith : -R≤R) (inR hy)]
        have h := ((tendsto_const_nhds (x:=y)).sub (conv y)).abs.const_mul (P y)
        simpa [yy] using h)
  simp only [integral_zero] at lim
  have small : ∀ᶠ n : ℕ in atTop, (∫ y,P y*|y-(A n y:ℝ)|)<ε := lim (gt_mem_nhds ep)
  obtain ⟨n,ineq⟩ := small.exists
  exact ⟨A n,ineq⟩

def sampled {R : ℝ} (p : ℝ) (A : ℝ →ₛ Icc (-R) R) (P : ℝ → ℝ) (x : ℝ) :=
  ∫ y,P y*kernel p (A y) x

theorem sampled_finite {R p : ℝ} (hp : 0<p) (A : ℝ →ₛ Icc (-R) R) {P : ℝ → ℝ} (dp : Density P) :
    FiniteGaussian (sampled p A P) := by
  classical
  let w (i : A.range) := ∫ y in A ⁻¹' {i.1}, P y
  have eval (K : Icc (-R) R → ℝ) :
      (∫ y,P y*K (A y))=∑ i : A.range,w i*K i.1 := by
    let f (i : A.range) := (A ⁻¹' {i.1}).indicator (fun y => P y*K i.1)
    have fi (i : A.range) : Integrable (f i) := (dp.2.2.1.mul_const _).indicator (A.measurableSet_fiber _)
    have point (y : ℝ) : P y*K (A y) = ∑ i : A.range,f i y := by
      let j : A.range := ⟨A y,A.mem_range_self y⟩
      rw [Finset.sum_eq_single j]
      · simp [f,j]
      · intro i _ hij
        exact indicator_of_notMem (show y∉A ⁻¹' {i.1} from fun eq => hij (Subtype.ext eq.symm)) _
      · simp
    simp_rw [point,integral_finsetSum _ (fun i _ => fi i)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [integral_indicator (A.measurableSet_fiber _),integral_mul_const]
  have one := eval (fun _ => 1)
  simp only [mul_one,dp.2.2.2] at one
  have prob := finiteGaussians_of_family w (fun _ => p) (fun i => -p*i.1.1)
    (fun i => integral_nonneg dp.2.1) (fun _ => hp) one.symm
  convert prob using 1
  ext x
  apply eval (fun z => kernel p z x)

theorem kernel_bound {p : ℝ} (hp : 0<p) (z x : ℝ) : ‖kernel p z x‖ ≤ p*scale := by
  rw [Real.norm_eq_abs,abs_of_pos (show 0<kernel p z x from (affineNormal_positive hp (-p*z)).2 x)]
  unfold kernel affineNormal
  rw [normal_formula]
  have e := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p*x+ -p*z)] : -((p*x+ -p*z)^2)/2≤0)
  calc
    _ ≤ p*(scale*1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e scale_pos.le) hp.le
    _ = _ := by ring

theorem kernel_integrable {P : ℝ → ℝ} (den : Density P) {p : ℝ} (hp : 0<p) (x : ℝ)
    {z : ℝ → ℝ} (mz : Measurable z) : Integrable (fun y => P y*kernel p (z y) x) := by
  apply (den.2.2.1.mul_const (p*scale)).mono'
  · apply den.1.continuous.aestronglyMeasurable.mul
    have c : Continuous (fun y => kernel p y x) := by
      unfold kernel affineNormal
      exact continuous_const.mul (normal_smooth.continuous.comp (by fun_prop))
    exact (c.measurable.comp mz).aestronglyMeasurable
  · apply ae_of_all
    intro y
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (den.2.1 y)]
    exact mul_le_mul_of_nonneg_left (kernel_bound hp _ x) (den.2.1 y)

theorem sampled_accuracy {P : ℝ → ℝ} (den : Density P) {R p : ℝ} (rp : 0≤R)
    (hp : 0<p) (inR : support P⊆Icc (-R) R) (A : ℝ →ₛ Icc (-R) R) (x : ℝ) :
    |sampled p A P x-(∫ y,P y*kernel p y x)| ≤ (p^2*scale)*(∫ y,P y*|y-(A y:ℝ)|) := by
  have ma := continuous_subtype_val.measurable.comp A.measurable
  have mi : Integrable (fun y => P y*kernel p (A y) x) := kernel_integrable den hp x (z:=fun y => (A y:ℝ)) ma
  have ni : Integrable (fun y => P y*kernel p y x) := kernel_integrable den hp x (z:=fun y => y) measurable_id
  have bound : Integrable (fun y => P y*|y-(A y:ℝ)|) := by
    apply (den.2.2.1.mul_const (2*R)).mono'
    · exact den.1.continuous.aestronglyMeasurable.mul ((continuous_abs.measurable.comp (measurable_id.sub ma)).aestronglyMeasurable)
    · apply ae_of_all; intro y
      rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (den.2.1 y)]
      by_cases z : P y=0
      · simp [z]
      have h := inR z
      apply mul_le_mul_of_nonneg_left _ (den.2.1 y)
      exact abs_le.mpr ⟨by linarith [h.1,(A y).2.2],by linarith [h.2,(A y).2.1]⟩
  unfold sampled
  rw [←integral_sub mi ni,←integral_const_mul]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (bound.const_mul _)
  apply ae_of_all;intro y
  dsimp only
  rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (den.2.1 y)]
  have h := kernel_lipschitz hp x (A y) y
  rw [abs_sub_comm (A y:ℝ) y] at h
  nlinarith [mul_le_mul_of_nonneg_left h (den.2.1 y)]

theorem sampled_tail {P : ℝ → ℝ} (den : Density P) {R p x : ℝ} (rp : 0≤R) (hp : 1≤p)
    (A : ℝ →ₛ Icc (-R) R) (far : 2*(R+1)≤|x|) : sampled p A P x ≤ scale*Real.exp (-(x^2)/16) := by
  unfold sampled
  have h := integral_mono (kernel_integrable den (by linarith) x (z:=fun y => (A y:ℝ)) (continuous_subtype_val.measurable.comp A.measurable))
    (den.2.2.1.mul_const (scale*Real.exp (-(x^2)/16))) (fun y => mul_le_mul_of_nonneg_left
      (kernel_tail hp rp (abs_le.mpr (A y).2) far) (den.2.1 y))
  simpa only [integral_mul_const,den.2.2.2,one_mul] using h

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval Function
open scoped Topology ContDiff

theorem convolution_rescale (P : ℝ → ℝ) {p : ℝ} (hp : 0<p) (x : ℝ) :
    (∫ y,P y*kernel p y x)=∫ z,normal z*P (x-z/p) := by
  let F (z : ℝ) := normal z*P (x-z/p)
  let H (z : ℝ) := F (z+p*x)
  have point (y : ℝ) : P y*kernel p y x=p*H (-p*y) := by
    unfold kernel affineNormal H F
    rw [show (-p*y+p*x)=p*x+ -p*y by ring,show x-(p*x+ -p*y)/p=y by field_simp [hp.ne'];ring]
    ring
  simp_rw [point]
  rw [integral_const_mul,Measure.integral_comp_mul_left H (-p),inv_neg,abs_neg,abs_of_pos (inv_pos.mpr hp)]
  change p*(p⁻¹*∫ z,F (z+p*x))=∫ z,F z
  rw [integral_add_right_eq_self,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem smooth_uniform_approx {P : ℝ → ℝ} (den : Density P) (compact : HasCompactSupport P)
    {R : ℝ} (rp : 0≤R) (inR : support P⊆Icc (-R) R) :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, FiniteGaussian (G n)) ∧
      (∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ n x, |G n x-P x|≤E n) ∧
      ∀ n x, 2*(R+1)≤|x| → G n x ≤ scale*Real.exp (-(x^2)/16) := by
  obtain ⟨B,hB⟩ := abs_bound den.1.continuous compact
  have b0 := (abs_nonneg _).trans (hB 0)
  obtain ⟨L,hL⟩ := abs_bound (contDiff_infty_iff_deriv.mp den.1).2.continuous compact.deriv
  have l0 := (abs_nonneg _).trans (hL 0)
  have lip : LipschitzWith ⟨L,l0⟩ P := lipschitzWith_of_nnnorm_deriv_le
    (den.1.differentiable (by simp)) (fun y => hL y)
  let p (n : ℕ) := (n:ℝ)+1
  have hp (n : ℕ) : 0<p n := by dsimp [p];positivity
  have h1 (n : ℕ) : 1≤p n := by dsimp [p]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let e (n : ℕ) := 1/(p n)
  have elim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let eps (n : ℕ) := e n/((p n)^2*scale)
  have pos (n : ℕ) : 0<eps n := div_pos (div_pos one_pos (hp _)) (mul_pos (sq_pos_of_pos (hp _)) scale_pos)
  choose A small using fun n => quantize den rp inR (pos n)
  let G (n : ℕ) := sampled (p n) (A n) P
  refine ⟨G,fun n => sampled_finite (hp n) (A n) den,?_,fun n x z => sampled_tail den rp (h1 n) (A n) z⟩
  let err (n : ℕ) (z : ℝ) := normal z*min B (L*|z| *e n)
  have non (n : ℕ) (z : ℝ) : 0≤min B (L*|z| *e n) := le_min b0 (mul_nonneg (mul_nonneg l0 (abs_nonneg _)) (div_nonneg zero_le_one (hp n).le))
  have sm (n : ℕ) : Continuous (err n) := normal_smooth.continuous.mul
    (continuous_const.min (by fun_prop))
  have lim := tendsto_integral_of_dominated_convergence (F:=err) (f:=fun _ : ℝ => (0:ℝ))
    (fun z => normal z*B) (fun n => (sm n).aestronglyMeasurable) (normal_model.2.2.1.mul_const _)
    (fun n => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (normal_model.2.1 z).le (non n z))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (normal_model.2.1 z).le)
    (ae_of_all _ fun z => by
      have h := ((tendsto_const_nhds (x:=B)).min (elim.const_mul (L*|z|))).const_mul (normal z)
      simpa [err,b0] using h)
  simp only [integral_zero] at lim
  refine ⟨fun n => e n+∫ z,err n z,by simpa using elim.add lim,?_⟩
  intro n x
  have samp := sampled_accuracy den rp (hp n) inR (A n) x
  have error1 : |G n x-(∫ y,P y*kernel (p n) y x)|≤e n := by
    have sq : 0<(p n)^2*scale := mul_pos (sq_pos_of_pos (hp _)) scale_pos
    exact samp.trans ((mul_le_mul_of_nonneg_left (small n).le sq.le).trans_eq
      (mul_div_cancel₀ _ sq.ne'))
  rw [convolution_rescale P (hp n)] at error1
  have pe (z : ℝ) : |P (x-z/p n)-P x|≤min B (L*|z| *e n) := by
    apply le_min
    · exact abs_le.mpr ⟨by linarith [den.2.1 (x-z/p n),(le_abs_self _).trans (hB x)],
        by linarith [den.2.1 x,(le_abs_self _).trans (hB (x-z/p n))]⟩
    · have d := lip.dist_le_mul (x-z/p n) x
      change |P (x-z/p n)-P x|≤L*|x-z/p n-x| at d
      rw [show x-z/p n-x= -(z/p n) by ring,abs_neg,abs_div,abs_of_pos (hp n)] at d
      simpa [e,div_eq_mul_inv,mul_assoc] using d
  have ip : Integrable (fun z => normal z*P (x-z/p n)) := by
    have meas : Continuous (fun z => P (x-z/p n)) := den.1.continuous.comp (show Continuous (fun z : ℝ => x-z/p n) by fun_prop)
    simpa only [mul_comm] using normal_model.2.2.1.bdd_mul meas.aestronglyMeasurable
      (ae_of_all _ fun z => hB (x-z/p n))
  have ie : Integrable (err n) := (normal_model.2.2.1.mul_const B).mono'
    (sm n).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (normal_model.2.1 z).le (non n z))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (normal_model.2.1 z).le)
  have error2 : |(∫ z,normal z*P (x-z/p n))-P x|≤∫ z,err n z := by
    have eq : P x=∫ z,normal z*P x := by rw [integral_mul_const,normal_model.2.2.2.1,one_mul]
    conv_lhs => rhs;rw [eq]
    rw [←integral_sub ip (normal_model.2.2.1.mul_const (P x))]
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ie
    apply ae_of_all; intro z
    dsimp only
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (normal_model.2.1 _)]
    exact mul_le_mul_of_nonneg_left (pe z) (normal_model.2.1 z).le
  exact (abs_sub_le _ _ _).trans (add_le_add error1 error2)

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped Topology ContDiff BigOperators

def pull (f : ℝ → ℝ) (p q x : ℝ) := p*f (p*x+q)
def imageReport (p q : ℝ) (I : Report) : Report := (p*I.1+q,p*I.2+q)

theorem pull_covered (f : ℝ → ℝ) {p : ℝ} (pp : 0<p) (q : ℝ) (I : Report) :
    covered (pull f p q) I=covered f (imageReport p q I) := by
  unfold covered mass pull imageReport
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f pp.ne']
  simp [smul_eq_mul,pp.ne']

theorem image_width (p q : ℝ) (I : Report) : width (imageReport p q I)=p*width I := by
  unfold width imageReport;dsimp;ring

theorem image_injective {p : ℝ} (pp : 0<p) (q : ℝ) : Function.Injective (imageReport p q) := by
  intro I J eq
  have x := congrArg Prod.fst eq;have y := congrArg Prod.snd eq
  change p*I.1+q=p*J.1+q at x
  change p*I.2+q=p*J.2+q at y
  exact Prod.ext ((mul_right_inj' pp.ne').mp (by linarith)) ((mul_right_inj' pp.ne').mp (by linarith))

theorem pull_weak {f : ℝ → ℝ} {p q α : ℝ} (pp : 0<p) (I : Report)
    (w : Weak α f (imageReport p q I)) : Weak α (pull f p q) I := by
  have wi := w.1
  rw [image_width] at wi
  refine ⟨pos_of_mul_pos_right wi pp.le,by rw [pull_covered f pp];exact w.2.1,?_⟩
  intro J ord len
  rw [pull_covered f pp]
  apply w.2.2
  · rw [image_width];exact mul_nonneg pp.le ord
  · rw [image_width,image_width];exact mul_le_mul_of_nonneg_left len pp.le

theorem pull_truth {f : ℝ → ℝ} {p q α : ℝ} (pp : 0<p) (I : Report)
    (w : Truth α f (imageReport p q I)) : Truth α (pull f p q) I := by
  have wi := w.1
  rw [image_width] at wi
  refine ⟨pos_of_mul_pos_right wi pp.le,by rw [pull_covered f pp];exact w.2.1,?_⟩
  intro J ord len ne
  rw [pull_covered f pp]
  apply w.2.2
  · rw [image_width];exact mul_nonneg pp.le ord
  · rw [image_width,image_width];exact mul_le_mul_of_nonneg_left len pp.le
  · exact fun eq => ne (image_injective pp q eq)

theorem truth_for_g {α p : ℝ} (ha : 0<α) (ha' : α<1) (pp : 0<p) (q : ℝ) :
    ∃ I, Truth α (affineNormal p q) I := by
  obtain ⟨r,hr,eq⟩ := centered_interval ha ha'
  let I : Report := ((-r-q)/p,(r-q)/p)
  refine ⟨I,pull_truth pp I ?_⟩
  have im : imageReport p q I=(-r,r) := by
    apply Prod.ext <;> dsimp [imageReport,I] <;> field_simp [pp.ne'] <;> ring
  rw [im];exact normal_truth ha ha' hr eq

theorem finite_positive {f : ℝ → ℝ} (hf : FiniteGaussian f) : PositiveDensity f := by
  obtain ⟨n,w,p,q,nn,pp,one,ef⟩ := hf
  rw [funext ef]
  have d (i : Fin n) := affineNormal_positive (pp i) (q i)
  have pos (x : ℝ) : 0 < ∑ i,w i*affineNormal (p i) (q i) x := by
    have somew : ∃ j,0<w j := by
      by_contra! h
      have zero (i : Fin n) := le_antisymm (h i) (nn i)
      simp [zero] at one
    obtain ⟨j,hj⟩ := somew
    apply Finset.sum_pos' (fun i _ => mul_nonneg (nn i) ((d i).2 x).le)
    exact ⟨j,Finset.mem_univ _,mul_pos hj ((d j).2 x)⟩
  have it (i : Fin n) := ((d i).1.2.2.1.const_mul (w i))
  refine ⟨⟨ContDiff.sum (fun i _ => contDiff_const.mul (d i).1.1),fun x => (pos x).le,
    integrable_finsetSum _ (fun i _ => it i),?_⟩,pos⟩
  rw [integral_finsetSum _ (fun i _ => it i)]
  simp only [integral_const_mul,fun i => (d i).1.2.2.2,mul_one,one]

def Envelope (f : ℝ → ℝ) (B c : ℝ) := ∀ x, |f x| ≤ B*Real.exp (-c*x^2)

theorem affine_envelope {p : ℝ} (pp : 0<p) (q : ℝ) :
    Envelope (affineNormal p q) (p*scale*Real.exp (q^2/2)) (p^2/4) := by
  intro x
  rw [abs_of_pos ((affineNormal_positive pp q).2 x),affineNormal,normal_formula]
  have exp : -((p*x+q)^2)/2 ≤ q^2/2 + -(p^2/4)*x^2 := by nlinarith [sq_nonneg (p*x+2*q)]
  rw [mul_assoc (p*scale),←Real.exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exp) (mul_nonneg pp.le scale_pos.le)

theorem envelope_mono {f : ℝ → ℝ} {B c d : ℝ} (b0 : 0≤B) (le : d≤c) (h : Envelope f B c) :
    Envelope f B d := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg x)])) b0)

theorem envelope_mix {f g : ℝ → ℝ} {B D c t : ℝ} (t0 : 0≤t) (t1 : t≤1)
    (b0 : 0≤B) (d0 : 0≤D) (hf : Envelope f B c) (hg : Envelope g D c) :
    Envelope (mixture f g t) (B+D) c := by
  intro x
  let e := Real.exp (-c*x^2)
  have ep : 0≤e := (Real.exp_pos _).le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg t0]
  have h1 := mul_le_mul_of_nonneg_left (hf x) (sub_nonneg.mpr t1)
  have h2 := mul_le_mul_of_nonneg_left (hg x) t0
  change _≤(B+D)*e
  change _ ≤ (1-t)*(B*e) at h1
  change _ ≤ t*(D*e) at h2
  linarith [mul_nonneg t0 (mul_nonneg b0 ep),mul_nonneg (sub_nonneg.mpr t1) (mul_nonneg d0 ep)]

theorem envelope_pull {f : ℝ → ℝ} {B c s t : ℝ} (hf : Envelope f B c) (b0 : 0≤B)
    (cp : 0<c) (h : 1/2≤s) (h' : s≤2) (ab : |t|≤1) :
    Envelope (pull f s t) (2*B*Real.exp c) (c/8) := by
  intro x
  have s0 : 0<s := by linarith
  have e : -c*(s*x+t)^2 ≤ c+ -(c/8)*x^2 := by
    have low : 0≤1+t := by linarith [(abs_le.mp ab).1]
    have up : 0≤1-t := by linarith [(abs_le.mp ab).2]
    have t2 : t^2≤1 := by nlinarith [mul_nonneg low up]
    have ss : 0≤s^2-1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤s+1/2 by linarith)]
    have b : (s*x+t)^2 ≥ x^2/8-1 := by
      nlinarith [sq_nonneg (s*x+2*t),mul_nonneg ss (sq_nonneg x)]
    nlinarith [mul_le_mul_of_nonneg_left b cp.le]
  rw [pull,abs_mul,abs_of_pos s0,mul_assoc (2*B),←Real.exp_add]
  calc
    _ ≤ s*(B*Real.exp (-c*(s*x+t)^2)) := mul_le_mul_of_nonneg_left (hf _) s0.le
    _ ≤ 2*(B*Real.exp (-c*(s*x+t)^2)) :=
      mul_le_mul_of_nonneg_right h' (mul_nonneg b0 (Real.exp_pos _).le)
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (by positivity)

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped Topology

theorem shortest_exists_positive {α : ℝ} (hp : 0<α) (hp' : α<1) {f : ℝ→ℝ} (hf : PositiveDensity f) :
    ∃ L, Shortest α f L := by
  let cf := hf.1.1.continuous
  let int := hf.1.2.2.1
  have lim : Tendsto (fun t : ℝ => mass f (-t) t) atTop (𝓝 1) := by
    rw [←hf.1.2.2.2]
    exact intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have mx : max α (1-α)<1 := max_lt hp' (by linarith)
  obtain ⟨R,Rpos,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim (lt_mem_nhds mx))).exists
  have middle : α < mass f (-R) R := (le_max_left _ _).trans_lt hm
  have big : 1-α < mass f (-R) R := (le_max_right _ _).trans_lt hm
  have total := integral_add_compl (s:=Ioc (-R) R) measurableSet_Ioc int
  change (∫ x in Ioc (-R) R, f x)+(∫ x in (Ioc (-R) R)ᶜ, f x)=_ at total
  have away (a b : ℝ) (ab : a≤b) (am : α≤mass f a b) : a≤R ∧ -R≤b := by
    have hit : ¬ Ioc a b ⊆ (Ioc (-R) R)ᶜ := by
      intro sub
      have le := setIntegral_mono_set (μ:=volume) (s:=Ioc a b) (t:=(Ioc (-R) R)ᶜ)
        int.integrableOn (ae_of_all _ fun x => (hf.2 x).le) (ae_of_all _ fun _ hx => sub hx)
      unfold mass at am big
      rw [intervalIntegral.integral_of_le ab] at am
      rw [intervalIntegral.integral_of_le (by linarith : -R≤R)] at big
      rw [hf.1.2.2.2] at total
      linarith
    constructor
    · by_contra! h
      apply hit
      intro x hx hy
      exact (h.trans hx.1).not_ge hy.2
    · by_contra! h
      apply hit
      intro x hx hy
      exact (hy.1.trans_le hx.2).not_ge h.le
  let B : Set (ℝ × ℝ) := Icc (-(3*R)) (3*R) ×ˢ Icc (-(3*R)) (3*R)
  let K := B ∩ {q : ℝ×ℝ | q.1≤q.2 ∧ α≤mass f q.1 q.2}
  have cm : Continuous (fun q : ℝ×ℝ => mass f q.1 q.2) := by
    simp_rw [mass_eq cf]
    exact ((primitive_cont cf).comp continuous_snd).sub ((primitive_cont cf).comp continuous_fst)
  have cp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_const cm))
  have inside : (-R,R)∈K := ⟨⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,by linarith,middle.le⟩
  obtain ⟨m,mem,min⟩ := cp.exists_isMinOn ⟨_,inside⟩ (continuous_snd.sub continuous_fst).continuousOn
  let L := m.2-m.1
  have cap : L≤2*R := by have h := min inside; change m.2-m.1≤R-(-R) at h; dsimp [L];linarith
  refine ⟨L,sub_nonneg.mpr mem.2.1,⟨m.1,?_⟩,?_⟩
  · dsimp [L]; simpa using mem.2.2
  · intro a b ab am
    by_cases wide : 2*R≤b-a
    · exact cap.trans wide
    obtain ⟨ha,hb⟩ := away a b ab am
    have small := lt_of_not_ge wide
    have candidate : (a,b)∈K :=
      ⟨⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,ab,am⟩
    exact min candidate

theorem weak_exists {α : ℝ} (ha : 0<α) (ha' : α<1) {f : ℝ → ℝ} (hf : PositiveDensity f) :
    ∃ I : Report, Weak α f I := by
  obtain ⟨L,hL⟩ := shortest_exists_positive ha ha' hf
  obtain ⟨a,h⟩ := hL.2.1
  have lp : 0<L := hL.1.lt_of_ne (by rintro rfl; simp [mass] at h;linarith)
  have upper {x y : ℝ} (xy : x≤y) (len : y-x≤L) : mass f x y≤α := by
    by_contra! gt
    obtain ⟨z,xz,zy,eq⟩ := mass_shorter hf.1.1.continuous ha xy gt
    have m := hL.2.2 x z xz eq.ge;linarith
  refine ⟨(a,a+L),by change 0<a+L-a;linarith,le_antisymm (upper (by linarith) (by linarith)) h,?_⟩
  rintro ⟨x,y⟩ ord w
  apply upper (sub_nonneg.mp ord)
  change y-x≤a+L-a at w;linarith

/-- Pointwise convergence of normalized nonnegative densities gives L¹ convergence. -/
theorem l1_of_pointwise {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (df : Density f) (dF : ∀ n,Density (F n))
    (pt : ∀ x,Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x,|F n x-f x|) atTop (𝓝 0) := by
  let m (n : ℕ) (x : ℝ) := min (F n x) (f x)
  have nn (n : ℕ) (x : ℝ) : 0≤m n x := le_min ((dF n).2.1 _) (df.2.1 _)
  have int (n : ℕ) : Integrable (m n) := df.2.2.1.mono'
    (((dF n).1.continuous.min df.1.continuous).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nn _ _)];exact min_le_right _ _)
  have lim := tendsto_integral_of_dominated_convergence (F:=m) (f:=f) f
    (fun n => (int n).aestronglyMeasurable) df.2.2.1 (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nn _ _)];exact min_le_right _ _)
    (ae_of_all _ fun x => by simpa [m] using (pt x).min (tendsto_const_nhds (x:=f x)))
  have eq (n : ℕ) : (∫ x,|F n x-f x|)=2-2*(∫ x,m n x) := by
    have point (x : ℝ) : |F n x-f x|=F n x+f x-2*m n x := by
      dsimp only [m]
      rcases le_total (F n x) (f x) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h];ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h];ring
    simp_rw [point]
    have added : Integrable (fun x => F n x+f x) := (dF n).2.2.1.add df.2.2.1
    rw [integral_sub added ((int n).const_mul _),
      integral_add (dF n).2.2.1 df.2.2.1,integral_const_mul,(dF n).2.2.2,df.2.2.2]
    ring
  simp_rw [eq]
  rw [df.2.2.2] at lim
  simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (lim.const_mul 2)

theorem mass_error {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (I : Report) :
    |covered f I-covered g I| ≤ ∫ x,|f x-g x| := by
  unfold covered mass
  rw [← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable]
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  exact setIntegral_le_integral (hf.sub hg).norm (ae_of_all _ fun x => abs_nonneg _)

theorem weak_stability {α : ℝ} (ha : 0<α) {f : ℝ → ℝ} (df : PositiveDensity f) {I : Report}
    (truth : Truth α f I) {F : ℕ → ℝ → ℝ} (dF : ∀ n,PositiveDensity (F n)) {A : ℕ → Report}
    (weak : ∀ n, Weak α (F n) (A n)) (L1 : Tendsto (fun n => ∫ x,|F n x-f x|) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 I) := by
  have masslim (J : ℕ → Report) :
      Tendsto (fun n => covered (F n) (J n)-covered f (J n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => mass_error (dF n).1.2.2.1 df.1.2.2.1 _) L1
  have fixed (J : Report) : Tendsto (fun n => covered (F n) J) atTop (𝓝 (covered f J)) := by
    have lim := (masslim (fun _ => J)).add (tendsto_const_nhds (x:=covered f J))
    simpa using lim
  have upper (ε : ℝ) (ep : 0<ε) : ∀ᶠ n in atTop, width (A n)<width I+ε := by
    let J : Report := (I.1,I.2+ε)
    have gi := intervalIntegral.intervalIntegral_pos_of_pos (df.1.1.continuous.intervalIntegrable I.2 (I.2+ε))
      df.2 (by linarith)
    have h := intervalIntegral.integral_add_adjacent_intervals (df.1.1.continuous.intervalIntegrable I.1 I.2)
      (df.1.1.continuous.intervalIntegrable I.2 (I.2+ε)) (μ:=volume)
    have gi' : α<covered f J := by
      have t := truth.2.1;unfold covered mass at t ⊢;dsimp [J];linarith
    filter_upwards [(fixed J) (lt_mem_nhds gi')] with n hn
    by_contra! ge
    have wJ : width J=width I+ε := by unfold width;dsimp [J];ring
    exact (weak n).2.2 J (wJ ▸ (by linarith [truth.1] : 0≤width I+ε)) (wJ ▸ ge) |>.not_gt hn
  have lim : Tendsto (fun t : ℝ => mass f (-t) t) atTop (𝓝 1) := by
    rw [←df.1.2.2.2]
    exact intervalIntegral_tendsto_integral df.1.2.2.1 tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨R,rp,fr⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim (lt_mem_nhds
    (by linarith : 1-α<1)))).exists
  let J : Report := (-R,R)
  have big : ∀ᶠ n in atTop,1-α<covered (F n) J := (fixed J) (lt_mem_nhds fr)
  let C := R+width I+2
  let K := Icc (-C) C ×ˢ Icc (-C) C
  have box : ∀ᶠ n in atTop,A n∈K := by
    filter_upwards [big,upper 1 (by norm_num)] with n hn hlen
    have mid : (Ioc (A n).1 (A n).2 ∩ Ioc (-R) R).Nonempty := by
      by_contra! dis
      have sub : Ioc (A n).1 (A n).2 ⊆ (Ioc (-R) R)ᶜ := by
        intro x hx h
        have e : x∈Ioc (A n).1 (A n).2 ∩ Ioc (-R) R := ⟨hx,h⟩
        rwa [dis] at e
      have fi := (dF n).1.2.2.1
      have co := (weak n).2.1
      have total := integral_add_compl (s:=Ioc (-R) R) measurableSet_Ioc fi
      rw [(dF n).1.2.2.2] at total
      change _<mass (F n) (-R) R at hn
      unfold covered mass at co
      unfold mass at hn
      rw [intervalIntegral.integral_of_le (sub_nonneg.mp (weak n).1.le)] at co
      rw [intervalIntegral.integral_of_le (by linarith : -R≤R)] at hn
      have compare := setIntegral_mono_set (μ:=volume) (s:=Ioc (A n).1 (A n).2) (t:=(Ioc (-R) R)ᶜ)
        fi.integrableOn (ae_of_all _ (dF n).1.2.1) (ae_of_all _ fun _ hx => sub hx)
      linarith
    obtain ⟨x,hx,hR⟩ := mid
    change (-C≤(A n).1 ∧ (A n).1≤C) ∧ -C≤(A n).2 ∧ (A n).2≤C
    unfold width at hlen
    have ti := truth.1;unfold width at ti
    dsimp [C,width]
    constructor <;> constructor <;> linarith [hx.1,hx.2,hR.1,hR.2]
  apply (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt (s:=K) box
  intro Q _ hQ
  obtain ⟨k,inc,conv⟩ := hQ.tendsto_subseq
  have wi : Tendsto (fun n => width (A (k n))) atTop (𝓝 (width Q)) :=
    (continuous_snd.sub continuous_fst).continuousAt.tendsto.comp conv
  have lo := ge_of_tendsto wi (Eventually.of_forall fun n => (weak (k n)).1.le)
  have hi : width Q≤width I := by
    by_contra! gt
    let e := (width Q-width I)/2
    have ep : 0<e := by dsimp [e];linarith
    have lim' := le_of_tendsto wi ((inc.tendsto_atTop.eventually (upper e ep)).mono fun _ h => h.le)
    dsimp [e] at lim';linarith
  have cc : Continuous (covered f) := by
    unfold covered;simp_rw [mass_eq df.1.1.continuous]
    exact ((primitive_cont df.1.1.continuous).comp continuous_snd).sub
      ((primitive_cont df.1.1.continuous).comp continuous_fst)
  have limit := ((masslim A).comp inc.tendsto_atTop).add (cc.continuousAt.tendsto.comp conv)
  have simpl : (fun i => covered (F (k i)) (A (k i))-covered f (A (k i))+covered f (A (k i)))=
      fun _ => α := by funext i;rw [sub_add_cancel,(weak _).2.1]
  change Tendsto (fun i => covered (F (k i)) (A (k i))-covered f (A (k i))+covered f (A (k i))) _
    (𝓝 (0+covered f Q)) at limit
  rw [simpl,zero_add] at limit
  exact Classical.byContradiction (fun ne => (truth.2.2 Q lo hi ne).ne (tendsto_nhds_unique limit tendsto_const_nhds))

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped Topology

def UniformApprox (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :=
  ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ n x, |F n x-f x|≤E n

def SharedEnvelope (F : ℕ → ℝ → ℝ) :=
  ∃ B c : ℝ, 0<B ∧ 0<c ∧ ∀ᶠ n in atTop, Envelope (F n) B c

theorem approx_moving {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (un : UniformApprox F f) (cf : Continuous f)
    {z : ℕ → ℝ} {x : ℝ} (t : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => F n (z n)) atTop (𝓝 (f x)) := by
  obtain ⟨E,el,eb⟩ := un
  have sub : Tendsto (fun n => F n (z n)-f (z n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => eb n _) el
  simpa using sub.add (cf.continuousAt.tendsto.comp t)

theorem compact_approximation {P : ℝ → ℝ} (den : Density P) (kP : HasCompactSupport P) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n,FiniteGaussian (F n)) ∧ UniformApprox F P ∧ SharedEnvelope F := by
  obtain ⟨r,rp,inc⟩ := kP.isBounded.subset_ball_lt (0:ℝ) 0
  have sub : Function.support P⊆Icc (-r) r := by
    intro x hx
    have d := inc (subset_tsupport P hx)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at d;exact abs_le.mp d.le
  obtain ⟨F,fin,un,tail⟩ := smooth_uniform_approx den kP rp.le sub
  obtain ⟨D,db⟩ := abs_bound den.1.continuous kP
  have dp := (abs_nonneg _).trans (db 0)
  obtain ⟨E,lim,ub⟩ := un
  let r' := 2*(r+1)
  let B := (D+1)*Real.exp (r'^2/16)+scale
  have bp : 0<B := add_pos (mul_pos (by linarith) (Real.exp_pos _)) scale_pos
  refine ⟨F,fin,⟨E,lim,ub⟩,B,1/16,bp,by norm_num,?_⟩
  filter_upwards [lim (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n en
  intro x
  rw [abs_of_pos ((finite_positive (fin n)).2 x)]
  by_cases far : r'≤|x|
  · calc
      _ ≤ scale*Real.exp (-(x^2)/16) := tail n x far
      _ ≤ B*Real.exp (-(1/16)*x^2) := by
        rw [show -(1/16:ℝ)*x^2= -(x^2)/16 by ring]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        dsimp [B];linarith [mul_nonneg (by linarith : 0≤D+1) (Real.exp_pos (r'^2/16)).le]
  · have low : 0≤r'-|x| := sub_nonneg.mpr (lt_of_not_ge far).le
    have up : 0≤r'+|x| := by dsimp [r'];positivity
    have dx : x^2≤r'^2 := by nlinarith [sq_abs x,mul_nonneg low up]
    have ee : 1≤Real.exp (r'^2/16)*Real.exp (-(1/16)*x^2) := by
      rw [←Real.exp_add,Real.one_le_exp_iff];linarith
    change E n<1 at en
    have fx : F n x≤D+1 := by linarith [(abs_le.mp (ub n x)).2,(le_abs_self _).trans (db x)]
    have big := mul_le_mul_of_nonneg_left ee (show 0≤D+1 by linarith)
    have sc := mul_nonneg scale_pos.le (Real.exp_pos (-(1/16)*x^2)).le
    exact fx.trans (by dsimp [B];nlinarith [big,sc])

theorem uniform_mix_gauss {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (un : UniformApprox F f) (g : ℝ → ℝ)
    {t : ℝ} (ht : t≤1) : UniformApprox (fun n => mixture (F n) g t) (mixture f g t) := by
  obtain ⟨E,lim,bound⟩ := un
  refine ⟨fun n => (1-t)*E n,by simpa using lim.const_mul (1-t),?_⟩
  intro n x
  unfold mixture
  rw [show (1-t)*F n x+t*g x-((1-t)*f x+t*g x)=(1-t)*(F n x-f x) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact mul_le_mul_of_nonneg_left (bound n x) (sub_nonneg.mpr ht)

theorem shared_mix {F : ℕ → ℝ → ℝ} (env : SharedEnvelope F) {g : ℝ → ℝ} {D d : ℝ}
    (dp : 0<D) (cp : 0<d) (eg : Envelope g D d) {t : ℕ → ℝ}
    (t0 : ∀ n,0≤t n) (t1 : ∀ n,t n≤1) : SharedEnvelope (fun n => mixture (F n) g (t n)) := by
  obtain ⟨B,c,bp,cpos,ef⟩ := env
  refine ⟨B+D,min c d,add_pos bp dp,lt_min cpos cp,?_⟩
  filter_upwards [ef] with n H
  exact envelope_mix (t0 n) (t1 n) bp.le dp.le (envelope_mono bp.le (min_le_left _ _) H)
    (envelope_mono dp.le (min_le_right _ _) eg)

theorem shared_mix_gaussian {F : ℕ → ℝ → ℝ} (env : SharedEnvelope F) {p : ℝ} (pp : 0<p)
    (q : ℝ) {t : ℕ → ℝ} (t0 : ∀ n,0≤t n) (t1 : ∀ n,t n≤1) :
    SharedEnvelope (fun n => mixture (F n) (affineNormal p q) (t n)) :=
  shared_mix env (mul_pos (mul_pos pp scale_pos) (Real.exp_pos _)) (by positivity)
    (affine_envelope pp q) t0 t1

/-- Normalize optimal intervals of approximating mixtures by affine changes of variable
that tend to the identity. A vanishing Gaussian component enforces uniqueness. -/
theorem pin_approximants {α : ℝ} (ha : 0<α) (ha' : α<1) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (finite : ∀ n, FiniteGaussian (F n)) (un : UniformApprox F f) (env : SharedEnvelope F)
    (df : PositiveDensity f) {I : Report} (truth : Truth α f I) :
    ∃ H : ℕ → ℝ → ℝ, (∀ n,FiniteGaussian (H n) ∧ Truth α (H n) I) ∧
      (∀ x,Tendsto (fun n => H n x) atTop (𝓝 (f x))) ∧ SharedEnvelope H := by
  have den n := finite_positive (finite n)
  choose A w using fun n => weak_exists ha ha' (den n)
  have l1 := l1_of_pointwise df.1 (fun n => (den n).1) (fun x =>
    approx_moving un df.1.1.continuous (tendsto_const_nhds (x:=x)))
  have conv := weak_stability ha df truth den w l1
  let p (n : ℕ) := width (A n)/width I
  let q (n : ℕ) := (A n).1-p n*I.1
  have pp (n : ℕ) : 0<p n := div_pos (w n).1 truth.1
  have lp : Tendsto p atTop (𝓝 1) := by
    have t := ((continuous_snd.sub continuous_fst).continuousAt.tendsto.comp conv).div_const (width I)
    change Tendsto p _ (𝓝 (width I/width I)) at t
    simpa [truth.1.ne'] using t
  have lq : Tendsto q atTop (𝓝 0) := by
    have aq := (continuous_fst.continuousAt.tendsto.comp conv).sub (lp.mul_const I.1)
    simpa [q] using aq
  let G (n : ℕ) := pull (F n) (p n) (q n)
  have gfin n : FiniteGaussian (G n) := finiteGaussian_affine (finite n) (pp n) (q n)
  have weakG n : Weak α (G n) I := by
    apply pull_weak (pp n)
    have eq : imageReport (p n) (q n) I=A n := by
      apply Prod.ext
      · dsimp [imageReport,q];ring
      · have e := div_mul_cancel₀ (width (A n)) truth.1.ne'
        change p n*width I=width (A n) at e
        unfold width at e; dsimp [imageReport,q];linarith
    rw [eq];exact w n
  have gpt (x : ℝ) : Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    have ax : Tendsto (fun n => p n*x+q n) atTop (𝓝 x) := by
      simpa using (lp.mul_const x).add lq
    simpa [G,pull] using lp.mul (approx_moving un df.1.1.continuous ax)
  have ge : SharedEnvelope G := by
    obtain ⟨B,c,bp,cp,bound⟩ := env
    refine ⟨2*B*Real.exp c,c/8,by positivity,by positivity,?_⟩
    filter_upwards [bound,lp (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)),
      lp (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
      lq.abs (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))] with n h l r t
    exact envelope_pull h bp.le cp l.le r.le t.le
  obtain ⟨v,z,vp,tg⟩ := pin ha ha' I truth.1
  let a (n : ℕ) := 1/((n:ℝ)+2)
  have a0 (n : ℕ) : 0<a n := by dsimp [a];positivity
  have a1 (n : ℕ) : a n<1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have az : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h using 1;funext n;dsimp [a];push_cast;ring
  let H (n : ℕ) := mixture (G n) (affineNormal v z) (a n)
  refine ⟨H,fun n => ⟨finiteGaussian_mix (gfin n) (finiteGaussian_single vp _) (a0 n).le (a1 n).le,
    mix_truth (finite_positive (gfin n)).1.1.continuous (affineNormal_positive vp _).1.1.continuous
      (weakG n) tg (a0 n) (a1 n)⟩,?_,shared_mix_gaussian ge vp z (fun n => (a0 n).le) (fun n => (a1 n).le)⟩
  intro x
  simpa [H,mixture] using (((tendsto_const_nhds (x:=(1:ℝ))).sub az).mul (gpt x)).add
    (az.mul_const (affineNormal v z x))

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore
open Filter Set MeasureTheory ShortestInterval
open scoped Topology

/-- Strict elicitability restricted to finite mixtures with a unique shortest interval. -/
def FiniteProper (α : ℝ) (s : Report → ℝ → ℝ) :=
  ∀ f, FiniteGaussian f → ∀ I,Truth α f I → Optimum s f I

theorem finite_gaussian_optimum {α : ℝ} {s : Report → ℝ → ℝ} (hs : FiniteProper α s)
    {p : ℝ} (pp : 0<p) (q : ℝ) (I : Report) (w : Truth α (affineNormal p q) I) :
    Optimum s (affineNormal p q) I := hs _ (finiteGaussian_single pp q) I w

theorem envelope_score_integrable {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ}
    (hs : FiniteProper α s) {I : Report} (li : 0<width I) (B : ℝ) {c : ℝ} (cp : 0<c) :
    Integrable (fun x => |s I x| *(B*Real.exp (-c*x^2))) := by
  let p := Real.sqrt (2*c)
  have pp : 0<p := Real.sqrt_pos.mpr (by positivity)
  have ps : p^2=2*c := Real.sq_sqrt (by positivity)
  obtain ⟨J,w⟩ := truth_for_g ha ha' pp 0
  have int := (finite_gaussian_optimum hs pp 0 J w I li).1
  have pos := mul_pos pp scale_pos
  apply (int.norm.const_mul (B/(p*scale))).congr (ae_of_all _ fun x => ?_)
  change B/(p*scale)*‖s I x*affineNormal p 0 x‖=_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ((affineNormal_positive pp 0).2 x),affineNormal,normal_formula,
    add_zero,show -((p*x)^2)/2= -c*x^2 by rw [mul_pow,ps];ring]
  field_simp [pp.ne',scale_pos.ne']

theorem pinned_limit_le {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ}
    (hs : FiniteProper α s) {I J : Report} (li : 0<width I) (lj : 0<width J)
    {H : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (truth : ∀ n,FiniteGaussian (H n) ∧ Truth α (H n) I)
    (conv : ∀ x,Tendsto (fun n => H n x) atTop (𝓝 (f x))) (env : SharedEnvelope H) :
    expScore s f I≤expScore s f J := by
  by_cases same : J=I
  · subst J;rfl
  obtain ⟨B,c,bp,cp,share⟩ := env
  have lim (K : Report) (lk : 0<width K) : Tendsto (fun n => expScore s (H n) K) atTop (𝓝 (expScore s f K)) := by
    have int n := (hs _ (truth n).1 _ (truth n).2 K lk).1
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |s K x| *(B*Real.exp (-c*x^2)))
      (Eventually.of_forall fun n => (int n).aestronglyMeasurable) _
      (envelope_score_integrable ha ha' hs lk B cp)
    · exact ae_of_all _ fun x => (conv x).const_mul (s K x)
    · filter_upwards [share] with n bound
      exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul_of_nonneg_left (bound x) (abs_nonneg _)
  exact le_of_tendsto_of_tendsto (lim I li) (lim J lj) (Eventually.of_forall fun n =>
    ((hs _ (truth n).1 _ (truth n).2 J lj).2 same).le)

theorem finite_limit_side {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ}
    (hs : FiniteProper α s) {P : ℝ → ℝ} (den : Density P) (kP : HasCompactSupport P)
    {I J : Report} (wi : Weak α P I) (lj : 0<width J) : expScore s P I≤expScore s P J := by
  obtain ⟨p,q,hp,w⟩ := pin ha ha' I wi.1
  let g := affineNormal p q
  have dg : PositiveDensity g := affineNormal_positive hp q
  obtain ⟨F,finite,un,env⟩ := compact_approximation den kP
  have at_t {t : ℝ} (t0 : 0<t) (t1 : t<1) :
      expScore s (mixture P g t) I≤expScore s (mixture P g t) J := by
    have dM := mix_positive den dg t0 t1
    have trueM := mix_truth den.1.continuous dg.1.1.continuous wi w t0 t1
    have mf (n : ℕ) := finiteGaussian_mix (finite n) (finiteGaussian_single hp q) t0.le t1.le
    have ue := uniform_mix_gauss un g t1.le
    have me := shared_mix_gaussian env hp q (t:=fun _ => t) (fun _ => t0.le) (fun _ => t1.le)
    obtain ⟨H,tt,conv,ee⟩ := pin_approximants ha ha' mf ue me dM trueM
    exact pinned_limit_le ha ha' hs wi.1 lj tt conv ee
  have intg (K : Report) (lk : 0<width K) : Integrable (fun x => s K x*g x) :=
    (finite_gaussian_optimum hs hp q I w K lk).1
  have intP (K : Report) (lk : 0<width K) : Integrable (fun x => s K x*P x) := by
    have inv : Continuous (fun x => (g x)⁻¹) := dg.1.1.continuous.inv₀ fun x => (dg.2 x).ne'
    have loc' := (intg K lk).locallyIntegrable.mul_continuous inv
    have loc : LocallyIntegrable (s K) volume := by
      convert loc' using 1
      funext x
      simp [mul_assoc,(dg.2 x).ne']
    simpa only [smul_eq_mul,mul_comm] using loc.integrable_smul_left_of_hasCompactSupport den.1.continuous kP
  let E (K : Report) (t : ℝ) := (1-t)*expScore s P K + t*expScore s g K
  have lim (K : Report) : Tendsto (E K) (𝓝[>] 0) (𝓝 (E K 0)) := by
    apply ContinuousWithinAt.tendsto;exact (by dsimp [E];fun_prop : Continuous (E K)).continuousWithinAt
  have le : E I 0≤E J 0 := le_of_tendsto_of_tendsto (lim I) (lim J) <| by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds] with t t0 t1
    have h := at_t t0 t1
    rw [mix_score (intP I wi.1) (intg I wi.1),mix_score (intP J lj) (intg J lj)] at h
    exact h
  simpa [E] using le

theorem finite_basis {α : ℝ} (ha : 0<α) (ha' : α<1) {s : Report → ℝ → ℝ} (hs : FiniteProper α s) :
    Basis α s :=
  ⟨fun _ q hp I w => finite_gaussian_optimum hs hp q I w,
    fun _ den k _ _ wi wj => le_antisymm (finite_limit_side ha ha' hs den k wi wj.1)
      (finite_limit_side ha ha' hs den k wj wi.1)⟩

end ShortestIntervalScore
end

section
namespace ShortestIntervalScore

/-- For every nontrivial coverage, no finite-expectation score strictly elicits the
unique shortest interval even on finite mixtures of Gaussians of positive variance. -/
theorem no_finite_gaussian_score {α : ℝ} (ha : 0<α) (ha' : α<1) (s : Report → ℝ → ℝ) :
    ¬FiniteProper α s :=
  fun hs => no_comparison_basis ha ha' s (finite_basis ha ha' hs)

end ShortestIntervalScore
end
