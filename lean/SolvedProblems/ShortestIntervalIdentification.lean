module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
open Filter Set MeasureTheory
open scoped Topology ContDiff

abbrev Readings (d : ℕ) := (Fin d → ℝ) × ℝ

def tests {d : ℕ} (v : Fin d → ℝ → ℝ) (a b : ℝ) : Submodule ℝ (Readings d) where
  carrier := {s | ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    (∀ j, Integrable (fun x => w x*v j x)) ∧ (∀ j, ∫ x,w x*v j x = s.1 j) ∧ w b-w a=s.2}
  zero_mem' := by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_,?_⟩ <;> simp
  add_mem' := by
    rintro s t ⟨f,sf,kf,intF,mf,df⟩ ⟨g,sg,kg,intG,mg,dg⟩
    refine ⟨f+g,sf.add sg,kf.add kg,?_,?_,?_⟩
    · intro j
      have H := (intF j).add (intG j)
      change Integrable (fun x => f x*v j x+g x*v j x) at H
      simpa only [Pi.add_apply,add_mul] using H
    · intro j; simp [add_mul,integral_add (intF j) (intG j),mf,mg]
    · change f b+g b-(f a+g a)=s.2+t.2; linarith
  smul_mem' := by
    rintro c s ⟨f,sf,kf,intF,mf,df⟩
    refine ⟨fun x => c*f x,contDiff_const.mul sf,kf.mul_left,?_,?_,?_⟩
    · intro j; simpa only [mul_assoc] using (intF j).const_mul c
    · intro j; simp [mul_assoc,integral_const_mul,mf]
    · change c*f b-c*f a=c*s.2; rw [←mul_sub,df]

def spike (b : ℝ) (n : ℕ) : ContDiffBump b where
  rOut := 1/(n+1:ℝ)
  rIn := (1/(n+1:ℝ))/2
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem spike_zero {x b : ℝ} (hx : x≠b) :
    ∀ᶠ n : ℕ in atTop,spike b n x=0 := by
  have lim : Tendsto (fun n : ℕ => (spike b n).rOut) atTop (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim (gt_mem_nhds (dist_pos.mpr hx))] with n hn
  exact (spike b n).zero_of_le_dist hn.le

theorem spike_one (b : ℝ) (n : ℕ) : spike b n b=1 :=
  (spike b n).one_of_mem_closedBall (Metric.mem_closedBall_self (spike b n).rIn_pos.le)

theorem spike_integral {v : ℝ → ℝ} (hv : Integrable v) (b : ℝ) :
    Tendsto (fun n => ∫ x, spike b n x*v x) atTop (𝓝 0) := by
  have lim := tendsto_integral_of_dominated_convergence (F:=fun n x => spike b n x*v x)
    (f:=fun _ : ℝ => (0:ℝ)) (fun x => ‖v x‖)
    (fun n => (spike b n).continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable) hv.norm
    (fun n => ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (spike b n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (spike b n).le_one) ?_
  · simpa using lim
  · have null : ∀ᵐ x : ℝ, x ≠ b := volume.ae_ne b
    filter_upwards [null] with x hx
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [spike_zero hx] with n hn
    simp [hn]

/-- An endpoint evaluation difference is independent of every finite list of
integral tests, even on compactly supported smooth perturbations. -/
theorem moment_bump {d : ℕ} (a b : ℝ) (ab : a≠b) (v : Fin d → ℝ → ℝ)
    (hv : ∀ j, Integrable (v j)) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ j, Integrable (fun x => w x*v j x)) ∧ (∀ j, ∫ x,w x*v j x = 0) ∧ w b-w a=1 := by
  let Z (n : ℕ) : Readings d := (fun j => ∫ x,spike b n x*v j x,spike b n b-spike b n a)
  have mem (n : ℕ) : Z n∈tests v a b := by
    refine ⟨spike b n,(spike b n).contDiff,(spike b n).hasCompactSupport,?_,fun _ => rfl,rfl⟩
    intro j
    apply (hv j).bdd_mul ((spike b n).continuous.aestronglyMeasurable)
    exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (spike b n).nonneg] using ((spike b n).le_one (x:=x))
  have lim : Tendsto Z atTop (𝓝 ((0,1) : Readings d)) := by
    apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr fun j => spike_integral (hv j) b
    · apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
      filter_upwards [spike_zero ab] with n hn
      simp [spike_one,hn]
  exact (tests v a b).closed_of_finiteDimensional.mem_of_tendsto lim (Eventually.of_forall mem)

end ShortestInterval
end

section
namespace ShortestInterval
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

/-- The density class in the original identification problem. -/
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

def perturb (w : ℝ → ℝ) (ε : ℝ) (x : ℝ) := normal x*(1+ε*w x)

theorem log_perturb_curvature {w : ℝ→ℝ} (hw : ContDiff ℝ ∞ w) (ε : ℝ)
    (pos : ∀ x, 0<1+ε*w x) (x : ℝ) :
    deriv (deriv (fun y => Real.log (perturb w ε y))) x =
      -1 + ε*deriv (deriv w) x/(1+ε*w x) - (ε*deriv w x)^2/(1+ε*w x)^2 := by
  let d (u : ℝ) := 1+ε*w u
  have dw (u : ℝ) := (hw.differentiable (by simp) u).hasDerivAt
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have dd (u : ℝ) : HasDerivAt d (ε*deriv w u) u := by
    exact ((dw u).const_mul ε).const_add 1
  have lf : (fun y => Real.log (perturb w ε y)) =
      fun y => Real.log scale-y^2/2+Real.log (d y) := by
    funext y
    rw [perturb,Real.log_mul (normal_model.2.1 y).ne' (pos y).ne',log_normal]
  have first : deriv (fun y => Real.log (perturb w ε y)) =
      fun u => -u+(ε*deriv w u)/(d u) := by
    rw [lf]; funext u
    have G := ((hasDerivAt_const u (Real.log scale)).sub (((hasDerivAt_id u).pow 2).div_const 2)).add
      ((dd u).log (pos u).ne')
    change HasDerivAt (fun y : ℝ => Real.log scale-y^2/2+Real.log (d y)) _ u at G
    rw [G.deriv]
    simp <;> ring
  rw [first]
  have deriv' := (hw'.differentiable (by simp) x).hasDerivAt
  have final := ((hasDerivAt_id x).neg.add (((deriv'.const_mul ε).div (dd x) (pos x).ne'))).deriv
  change deriv (fun u => -u+ε*deriv w u/d u) x = _
  change deriv (fun u => -u+ε*deriv w u/d u) x = _ at final
  rw [final]
  change _ = -1+ε*deriv (deriv w) x/d x-(ε*deriv w x)^2/(d x)^2
  have dn : d x≠0 := (pos x).ne'
  field_simp [dn]
  ring

/-- Every compactly supported smooth multiplicative direction of zero Gaussian mean
admits a strictly positive step preserving the manuscript's strong curvature inequality. -/
theorem admissible_perturbation {w : ℝ→ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hmean : ∫ x,w x*normal x=0) (δ : ℝ) (δpos : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ Model (perturb w ε) := by
  have hw' := (contDiff_infty_iff_deriv.mp hw).2
  have hw'' := (contDiff_infty_iff_deriv.mp hw').2
  obtain ⟨C,cb⟩ := abs_bound hw.continuous hc
  obtain ⟨K,kb⟩ := abs_bound hw''.continuous hc.deriv.deriv
  have cp : 0≤C := (abs_nonneg _).trans (cb 0)
  have kp : 0≤K := (abs_nonneg _).trans (kb 0)
  let M := 4*(1+C+K)+δ⁻¹
  have invpos := inv_pos.mpr δpos
  have mp : 0<M := by dsimp [M]; linarith
  let ε := M⁻¹
  have ep : 0<ε := inv_pos.mpr mp
  have cancel : ε*M=1 := inv_mul_cancel₀ mp.ne'
  have ec : ε*C<1/4 := by
    have := mul_lt_mul_of_pos_left (show C < M/4 by dsimp [M]; linarith) ep
    nlinarith only [this,cancel]
  have ek : ε*K<1/4 := by
    have := mul_lt_mul_of_pos_left (show K < M/4 by dsimp [M]; linarith) ep
    nlinarith only [this,cancel]
  have low (x : ℝ) : 1/2 < 1+ε*w x := by
    have h := (abs_le.mp (cb x)).1
    linarith [mul_le_mul_of_nonneg_left h ep.le]
  have pos (x : ℝ) : 0<1+ε*w x := lt_trans (by norm_num) (low x)
  have int := normal_model.2.2.1
  have wi := int.bdd_mul hw.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).symm ▸ cb x)
  have expn : perturb w ε=fun x => normal x+ε*(w x*normal x) := by
    funext x; unfold perturb; ring
  have tiny : ε<δ := by
    apply (inv_lt_comm₀ mp δpos).mpr
    dsimp [M]; linarith
  refine ⟨ε,ep,tiny,?_,fun x => mul_pos (normal_model.2.1 x) (pos x),?_,?_,?_⟩
  · exact normal_smooth.mul (contDiff_const.add (contDiff_const.mul hw))
  · rw [expn]
    exact int.add (wi.const_mul ε)
  · rw [expn,integral_add int (wi.const_mul ε),integral_const_mul,hmean,mul_zero,add_zero]
    exact normal_model.2.2.2.1
  · intro x
    rw [log_perturb_curvature hw ε pos x]
    have upper : ε*deriv (deriv w) x/(1+ε*w x) < 1/2 := by
      apply (div_lt_iff₀ (pos x)).mpr
      have h := (abs_le.mp (kb x)).2
      linarith [mul_le_mul_of_nonneg_left h ep.le,low x]
    linarith [div_nonneg (sq_nonneg (ε*deriv w x)) (sq_nonneg (1+ε*w x))]

end ShortestInterval
end

section
namespace ShortestInterval
open Filter Set MeasureTheory
open scoped Topology

/-- Cumulative primitive based at zero; differences give oriented interval mass. -/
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

theorem shorter_when_unbalanced {f : ℝ→ℝ} (cf : Continuous f) {b α : ℝ}
    (hb : 0<b) (hα : 0<α) (hm : mass f (-b) b=α) (edge : f b≠f (-b)) :
    ∃ a z, a≤z ∧ α≤mass f a z ∧ z-a<2*b := by
  let F (u : ℝ) := mass f (u-b) (u+b)
  have at0 : F 0=α := by simpa [F] using hm
  have shift : ∃ u, α<F u := by
    by_contra! no
    have loc : IsLocalMax F 0 := Eventually.of_forall fun u => at0 ▸ no u
    have der := (window_deriv cf b 0).deriv
    change deriv F 0 = _ at der
    rw [loc.deriv_eq_zero] at der
    simp at der
    exact edge (by linarith)
  obtain ⟨u,more⟩ := shift
  let a := u-b
  let z := u+b
  have cz : Continuous (fun x => mass f a x) := by
    simp_rw [mass_eq cf]; exact (primitive_cont cf).sub continuous_const
  have az : a<z := by dsimp [a,z]; linarith
  obtain ⟨j,hj,eq⟩ := intermediate_value_Icc az.le cz.continuousOn
    (show α∈Icc (mass f a a) (mass f a z) from ⟨by simpa [mass] using hα.le,more.le⟩)
  have sub : j<z := hj.2.lt_of_ne (by rintro rfl; exact more.ne eq.symm)
  exact ⟨a,j,hj.1,eq.ge,by dsimp [a,z] at *; linarith⟩

end ShortestInterval
end

section
namespace ShortestInterval
open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- Compactness gives an actual shortest interval, despite the unbounded outcome space. -/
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
namespace ShortestInterval
open MeasureTheory Set
open scoped ContDiff

def feasible (α : ℝ) (f : ℝ → ℝ) : Set ℝ := {L | 0 ≤ L ∧ ∃ a, α ≤ mass f a (a+L)}
def length (α : ℝ) (f : ℝ → ℝ) := sInf (feasible α f)

theorem length_eq {α f L} (h : Shortest α f L) : length α f=L := by
  have below : BddBelow (feasible α f) := ⟨0,fun _ h => h.1⟩
  have mem : L∈feasible α f := ⟨h.1,h.2.1⟩
  refine le_antisymm (csInf_le below mem) (le_csInf ⟨L,mem⟩ ?_)
  intro t ht
  obtain ⟨nonneg,a,ha⟩ := ht
  have := h.2.2 a (a+t) (by linarith) ha
  linarith

theorem length_le {α f a z} (h : a≤z) (cover : α≤mass f a z) : length α f≤z-a :=
  csInf_le ⟨0,fun _ hf => hf.1⟩ (show z-a ∈ feasible α f from
    ⟨sub_nonneg.mpr h,⟨a,by rwa [add_sub_cancel]⟩⟩)

def expectation (f v : ℝ → ℝ) := ∫ x,v x*f x

/-- For every finite number of one-observation tests, the Gaussian report fiber
contains another positive smooth strongly log-concave density with strictly shorter
minimum prediction-interval length. The new density is a compactly supported smooth
multiplicative perturbation of the standard normal. -/
theorem gaussian_fiber {α : ℝ} (hα : 0<α) (hα' : α<1) {d : ℕ} {R : Type*}
    (report : (ℝ→ℝ)→R) (V : R → Fin d → ℝ → ℝ)
    (integrable : ∀ j, Integrable (fun x => V (report normal) j x*normal x))
    (identify : ∀ f, Model f → ∀ r, (∀ j, expectation f (V r j)=0) ↔ report f=r) :
    ∃ w : ℝ→ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ ∀ δ : ℝ, 0<δ → ∃ ε : ℝ, 0<ε ∧ ε<δ ∧
      Model (perturb w ε) ∧ report (perturb w ε)=report normal ∧
      length α (perturb w ε)<length α normal := by
  obtain ⟨b,bpos,exactMass⟩ := centered_interval hα hα'
  let S := Ioc (-b) b
  let v : Fin ((d+1)+1) → ℝ → ℝ := Fin.cons normal (Fin.cons (S.indicator normal)
    (fun j x => V (report normal) j x*normal x))
  have int (j) : Integrable (v j) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => integrable j) i) j
    · exact normal_model.2.2.1
    · exact normal_model.2.2.1.indicator measurableSet_Ioc
  obtain ⟨w,smooth,compact,wi,zero,diff⟩ := moment_bump (-b) b (by linarith) v int
  have total := zero 0
  change ∫ x,w x*normal x=0 at total
  refine ⟨w,smooth,compact,?_⟩
  intro δ δpos
  obtain ⟨ε,ep,tiny,good⟩ := admissible_perturbation smooth compact total δ δpos
  let g := perturb w ε
  have window : (∫ x in (-b)..b,w x*normal x)=0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [←integral_indicator (s:=Ioc (-b) b) measurableSet_Ioc]
    have ident : (Ioc (-b) b).indicator (fun x => w x*normal x)=fun x => w x*v (Fin.succ 0) x := by
      funext x
      by_cases hx : x∈S <;> simp [v,S,Set.indicator,hx] at *
    rw [ident]
    exact zero _
  have gm : mass g (-b) b=α := by
    have split : g=fun x => normal x+ε*(w x*normal x) := by funext x; dsimp [g,perturb];ring
    change (∫ x in (-b)..b,g x)=α
    have intw : Integrable (fun x => w x*normal x) := wi 0
    rw [split,intervalIntegral.integral_add normal_model.2.2.1.intervalIntegrable
        (intw.const_mul ε).intervalIntegrable,intervalIntegral.integral_const_mul,window,mul_zero,add_zero]
    exact exactMass
  have edge : g b≠g (-b) := by
    have eq : normal (-b)=normal b := by simp [normal_formula]
    intro bad
    change normal b*(1+ε*w b)=normal (-b)*(1+ε*w (-b)) at bad
    rw [eq] at bad
    have inactive := (mul_left_cancel₀ (normal_model.2.1 b).ne' bad)
    have e : ε*(w b-w (-b))=0 := by linarith
    rw [diff,mul_one] at e
    exact ep.ne' e
  have keep : report g=report normal := by
    apply (identify g good _).mp
    intro j
    have z := zero j.succ.succ
    have ig := wi j.succ.succ
    change Integrable (fun x => w x*(V (report normal) j x*normal x)) at ig
    change ∫ x,w x*(V (report normal) j x*normal x)=0 at z
    have split : (fun x => V (report normal) j x*g x) =
        fun x => V (report normal) j x*normal x+ε*(w x*(V (report normal) j x*normal x)) := by
      funext x; dsimp [g,perturb]; ring
    rw [expectation,split,integral_add (integrable j) (ig.const_mul ε),integral_const_mul,z,mul_zero,add_zero]
    exact (identify normal normal_model _).mpr rfl j
  obtain ⟨a,z,az,cover,short⟩ := shorter_when_unbalanced good.1.continuous bpos hα gm edge
  exact ⟨ε,ep,tiny,good,keep,(length_le az cover).trans_lt
    ((length_eq (normal_shortest bpos exactMass)).symm ▸ short)⟩

/-- No finite-dimensional strictly identifiable intermediate can recover even the length
via any final link. The equations need be integrable only at their Gaussian truthful report. -/
theorem no_length_link {α : ℝ} (hα : 0<α) (hα' : α<1) {d : ℕ} {R : Type*}
    (report : (ℝ→ℝ)→R) (V : R → Fin d → ℝ → ℝ)
    (integrable : ∀ j, Integrable (fun x => V (report normal) j x*normal x))
    (identify : ∀ f, Model f → ∀ r, (∀ j, expectation f (V r j)=0) ↔ report f=r)
    (link : R→ℝ) : ¬∀ f, Model f → link (report f)=length α f := by
  intro recovers
  obtain ⟨w,-,-,steps⟩ := gaussian_fiber hα hα' report V integrable identify
  obtain ⟨ε,-,-,good,keep,lt⟩ := steps 1 zero_lt_one
  rw [←recovers _ good,keep,recovers _ normal_model] at lt
  exact lt_irrefl _ lt

theorem no_interval_link {α : ℝ} (hα : 0<α) (hα' : α<1) {d : ℕ} {R : Type*}
    (report : (ℝ→ℝ)→R) (V : R → Fin d → ℝ → ℝ)
    (integrable : ∀ j, Integrable (fun x => V (report normal) j x*normal x))
    (identify : ∀ f, Model f → ∀ r, (∀ j, expectation f (V r j)=0) ↔ report f=r)
    (link : R→ℝ×ℝ) :
    ¬∀ f, Model f → Shortest α f ((link (report f)).2-(link (report f)).1) := by
  intro recover
  exact no_length_link hα hα' report V integrable identify (fun r => (link r).2-(link r).1)
    (fun f hf => (length_eq (recover f hf)).symm)

end ShortestInterval
end
