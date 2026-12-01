module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section

section
namespace InformationFluctuations
open MeasureTheory Set Real Metric
open scoped Nat ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
def dim (n : ℕ) : ℝ := n+1
def densityMeasure {Ω : Type*} [MeasureSpace Ω] (ρ : Ω→ℝ) : Measure Ω :=
  volume.withDensity fun x => (Real.toNNReal (ρ x) : ℝ≥0∞)

theorem density_integral {Ω : Type*} [MeasureSpace Ω] {ρ : Ω→ℝ}
    (m : Measurable ρ) (nn : ∀ x,0≤ρ x) (g : Ω→ℝ) :
    (∫ x,g x ∂densityMeasure ρ)=∫ x,ρ x*g x := by
  rw [densityMeasure,integral_withDensity_eq_integral_smul m.real_toNNReal]
  simp [NNReal.smul_def,Real.coe_toNNReal,nn]

theorem density_integrable {Ω : Type*} [MeasureSpace Ω] {ρ : Ω→ℝ}
    (m : Measurable ρ) (nn : ∀ x,0≤ρ x) (g : Ω→ℝ) :
    Integrable g (densityMeasure ρ) ↔ Integrable (fun x => ρ x*g x) := by
  rw [densityMeasure,integrable_withDensity_iff_integrable_smul m.real_toNNReal]
  simp [NNReal.smul_def,Real.coe_toNNReal,nn]

def information {E : Type*} (ρ : E→ℝ) (x : E) := -Real.log (ρ x)
end InformationFluctuations
end

section
namespace InformationFluctuations
open Set MeasureTheory Real Filter
open scoped Topology

/-- A normalized log-concave Lebesgue density on real Euclidean space of dimension n+1. -/
structure InformationSource (n : ℕ) where
  density : Space n → ℝ
  measurable : Measurable density
  nonnegative : ∀x,0≤density x
  probability : IsProbabilityMeasure (densityMeasure density)
  logConcave : ConvexOn ℝ {x | 0<density x} (information density)
  integrable : Integrable (information density) (densityMeasure density)

def InformationSource.centered {n : ℕ} (s : InformationSource n) (x : Space n) : ℝ :=
  (information s.density x - ∫y,information s.density y ∂densityMeasure s.density)/sqrt (dim n)

def InformationSource.law {n : ℕ} (s : InformationSource n) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨densityMeasure s.density,s.probability⟩ : ProbabilityMeasure (Space n)) s.centered

/-- Weak convergence along a sequence of unbounded Euclidean dimensions. -/
def WeakInfoLimit (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (s : ∀ k, InformationSource (d k)),
    Tendsto d atTop atTop ∧ Tendsto (fun k => (s k).law) atTop (𝓝 μ)

/-- A centered density is a standard Gaussian times a log-concave factor if and only if
its log-density plus the Gaussian quadratic is concave on its positive support.
The factor is zero outside this convex support, allowing extended-real convex potentials. -/
def LimitTarget (μ : ProbabilityMeasure ℝ) : Prop :=
  (μ : Measure ℝ)=Measure.dirac 0 ∨ ∃ p : ℝ→ℝ, Measurable p ∧ (∀z,0≤p z) ∧
    (μ : Measure ℝ)=densityMeasure p ∧ Integrable id (μ : Measure ℝ) ∧
    (∫z,z ∂(μ : Measure ℝ))=0 ∧ ConcaveOn ℝ {z | 0<p z} (fun z => log (p z)+z^2/2)

end InformationFluctuations
end

section
namespace InformationLimits
open Real Filter Set Topology
/-- Quadratic expansion valid also at zero, where Lean sets a real quotient by zero to zero. -/
def expError (z : ℝ) := (exp z-1-z-z^2/2)/z^2

theorem expError_limit : Tendsto expError (𝓝 0) (𝓝 0) := by
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  refine h.congr (fun z => ?_)
  simp [expError,Finset.sum_range_succ,Nat.factorial]
  ring

theorem expError_eq (z : ℝ) : expError z*z^2 = exp z-1-z-z^2/2 := by
  by_cases hz : z=0
  · simp [hz,expError]
  · unfold expError; field_simp

theorem exp_quadratic_limit {t u : ℕ→ℝ} {v : ℝ} (ht : Tendsto t atTop (𝓝 0))
    (nz : ∀ n,t n≠0) (hu : Tendsto u atTop (𝓝 v)) (a : ℝ) :
    Tendsto (fun n => (exp (t n*a+(t n)^2*u n)-1-t n*a)/(t n)^2)
      atTop (𝓝 (v+a^2/2)) := by
  let b n := a+t n*u n
  have hb : Tendsto b atTop (𝓝 a) := by simpa [b] using (tendsto_const_nhds (x:=a)).add (ht.mul hu)
  have he : Tendsto (fun n => expError (t n*b n)) atTop (𝓝 0) := by
    apply expError_limit.comp
    simpa using ht.mul hb
  have res := (hu.add ((hb.pow 2).div_const 2)).add (he.mul (hb.pow 2))
  simp only [zero_mul,add_zero] at res
  refine res.congr (fun n => ?_)
  have q := expError_eq (t n*b n)
  have uq : t n*b n=t n*a+(t n)^2*u n := by dsimp [b];ring
  rw [← uq]
  apply (eq_div_iff (pow_ne_zero _ (nz n))).2
  dsimp [b] at *
  nlinarith only [q]

/-- Pointwise limits of finite log-densities inherit the full Gaussian curvature from the
concavity of the exponentially tilted roots, without distributional smoothness hypotheses. -/
theorem gaussian_curvature_of_profile {s : Set ℝ} (cs : Convex ℝ s)
    {t : ℕ→ℝ} (pos : ∀ n,0<t n) (ht : Tendsto t atTop (𝓝 0))
    {l : ℝ→ℝ} {u : ℕ→ℝ→ℝ} {D : ℕ→Set ℝ}
    (domain : ∀ x∈s,∀ᶠ n in atTop,x∈D n)
    (profile : ∀ n,ConcaveOn ℝ (D n) (fun x=>exp (t n*x+(t n)^2*u n x)))
    (lim : ∀ x∈s,Tendsto (fun n=>u n x) atTop (𝓝 (l x))) :
    ConcaveOn ℝ s (fun x=>l x+x^2/2) := by
  refine ⟨cs,?_⟩
  intro x hx y hy a b ha hb hab
  let z := a*x+b*y
  have hz : z∈s := cs hx hy ha hb hab
  have neq := fun n => (pos n).ne'
  let F (x : ℝ) n := (exp (t n*(x-z)+(t n)^2*u n x)-1-t n*(x-z))/(t n)^2
  have L (x : ℝ) (h : x∈s) : Tendsto (F x) atTop (𝓝 (l x+(x-z)^2/2)) :=
    exp_quadratic_limit ht neq (lim x h) (x-z)
  have ev : ∀ᶠ n in atTop, a*F x n+b*F y n≤F z n := by
    filter_upwards [domain x hx,domain y hy] with n hxn hyn
    have h := (profile n).2 hxn hyn ha hb hab
    change a*exp (t n*x+(t n)^2*u n x)+b*exp (t n*y+(t n)^2*u n y)
      ≤exp (t n*z+(t n)^2*u n z) at h
    have tr (w : ℝ) : exp (t n*(w-z)+(t n)^2*u n w)=exp (t n*w+(t n)^2*u n w)*exp (-(t n*z)) := by
      rw [← exp_add];congr 1;ring
    have h' := mul_le_mul_of_nonneg_right h (exp_pos (-(t n*z))).le
    dsimp only [F]
    rw [tr x,tr y,tr z]
    simp only [mul_div_assoc',←add_div]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos (pos n))).mpr
    have cancel : a*(x-z)+b*(y-z)=0 := by dsimp [z];linear_combination -(a*x+b*y)*hab
    nlinarith only [show a*(exp (t n*x+(t n)^2*u n x)*exp (-(t n*z)))+
        b*(exp (t n*y+(t n)^2*u n y)*exp (-(t n*z)))≤exp (t n*z+(t n)^2*u n z)*exp (-(t n*z)) by
          simpa only [add_mul,mul_assoc] using h',
      hab,show t n*(a*(x-z)+b*(y-z))=0 by rw [cancel,mul_zero]]
  have h := le_of_tendsto_of_tendsto (((L x hx).const_mul a).add ((L y hy).const_mul b)) (L z hz) ev
  simp only [sub_self,zero_pow (by decide : 2≠0),zero_div,add_zero] at h
  change a*(l x+x^2/2)+b*(l y+y^2/2)≤l z+z^2/2
  have e : a*(x-z)^2+b*(y-z)^2 = a*x^2+b*y^2-z^2 := by
    dsimp [z]
    linear_combination (a*x+b*y)^2*hab
  linarith

end InformationLimits
end

section
namespace InformationFluctuations
open Real Filter Topology MeasureTheory
def rootDim (n : ℕ) := sqrt ((n:ℝ)+1)
def shortStep (n : ℕ) := (rootDim n)⁻¹
theorem rootDim_pos (n : ℕ) : 0<rootDim n := by unfold rootDim; positivity
theorem rootDim_sq (n : ℕ) : (rootDim n)^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
theorem shortStep_pos (n : ℕ) : 0<shortStep n := inv_pos.mpr (rootDim_pos n)
theorem shortStep_limit : Tendsto shortStep atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
def profileWidth (n : ℕ) (H : ℝ→ℝ) (z : ℝ) := 1+shortStep n*z+(shortStep n)^2*H z
def profileWeight (n : ℕ) (H : ℝ→ℝ) (z : ℝ) :=
  exp (-(rootDim n*z))*(max (profileWidth n H z) 0)^(n+1)

theorem exponent_cancel (n : ℕ) (z u : ℝ) :
    exp (-(rootDim n*z)) * (exp (shortStep n*z+(shortStep n)^2*u))^(n+1) = exp u := by
  rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1
  rw [Nat.cast_succ,←rootDim_sq n,shortStep]
  field_simp [(rootDim_pos n).ne'];ring

theorem profile_weight_limit (H : ℝ→ℝ) (z : ℝ) :
    Tendsto (fun n => profileWeight n H z) atTop (𝓝 (exp (H z-z^2/2))) := by
  let v := H z-z^2/2
  have compare (a : ℝ) :
      Tendsto (fun n => (exp (shortStep n*z+(shortStep n)^2*a)-1-shortStep n*z)/(shortStep n)^2) atTop (𝓝 (a+z^2/2)) :=
    InformationLimits.exp_quadratic_limit shortStep_limit (fun n => (shortStep_pos n).ne') tendsto_const_nhds z
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,hb'⟩ : ∃ a<v,b<exp a := by
      obtain ⟨a,ha,hb'⟩ := (Real.continuous_exp.continuousAt.continuousWithinAt (s:=Set.Iio v)).tendsto.eventually_const_lt hb |>.and self_mem_nhdsWithin |>.exists
      exact ⟨a,hb',ha⟩
    have hl : a+z^2/2 < H z := by dsimp [v] at ha;linarith
    filter_upwards [(compare a).eventually_lt_const hl] with n hn
    have step := (div_lt_iff₀ (sq_pos_of_pos (shortStep_pos n))).mp hn
    have h : exp (shortStep n*z+(shortStep n)^2*a) ≤ max (profileWidth n H z) 0 :=
      (show _ ≤ profileWidth n H z by unfold profileWidth;linarith).trans (le_max_left _ _)
    apply hb'.trans_le
    rw [←exponent_cancel n z a];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h _) (exp_pos _).le
  · intro b hb
    obtain ⟨a,ha,hb'⟩ : ∃ a>v,exp a<b := by
      obtain ⟨a,ha,hb'⟩ := (Real.continuous_exp.continuousAt.continuousWithinAt (s:=Set.Ioi v)).tendsto.eventually_lt_const hb |>.and self_mem_nhdsWithin |>.exists
      exact ⟨a,hb',ha⟩
    have hl : H z < a+z^2/2 := by dsimp [v] at ha;linarith
    filter_upwards [(compare a).eventually_const_lt hl] with n hn
    have step := (lt_div_iff₀ (sq_pos_of_pos (shortStep_pos n))).mp hn
    have h : max (profileWidth n H z) 0 ≤ exp (shortStep n*z+(shortStep n)^2*a) :=
      max_le (by unfold profileWidth;linarith) (exp_pos _).le
    apply lt_of_le_of_lt _ hb'
    rw [←exponent_cancel n z a];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) h _) (exp_pos _).le

theorem profile_weight_bound (n : ℕ) (H : ℝ→ℝ) (z : ℝ) : profileWeight n H z ≤ exp (H z) := by
  rw [←exponent_cancel n z (H z)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (exp_pos _).le
  unfold profileWidth
  linarith only [Real.add_one_le_exp (shortStep n*z+(shortStep n)^2*H z)]

end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Finset Filter Topology
open scoped ENNReal
variable {n : ℕ}

def firstCoord (x : Space n) := x 0
def profileBody (n : ℕ) (s : Set ℝ) (w : ℝ → ℝ) : Set (Space n) :=
  {x | firstCoord x ∈ s ∧ ∀ j : Fin n, 0 ≤ x j.succ ∧ x j.succ ≤ w (firstCoord x)}

theorem first_meas : Measurable (firstCoord (n:=n)) := (PiLp.continuous_apply _ _ _).measurable
theorem body_meas {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ→ℝ} (hw : Measurable w) :
    MeasurableSet (profileBody n s w) := by
  apply (first_meas hs).inter
  change MeasurableSet {x : Space n | ∀ j : Fin n,0 ≤ x j.succ ∧ x j.succ ≤ w (firstCoord x)}
  simp only [setOf_forall,setOf_and]
  exact MeasurableSet.iInter fun (j : Fin n) =>
    (measurableSet_le measurable_const (PiLp.continuous_apply _ _ j.succ).measurable).inter
      (measurableSet_le (PiLp.continuous_apply _ _ j.succ).measurable (hw.comp first_meas))

theorem body_convex {s : Set ℝ} {w : ℝ→ℝ} (hw : ConcaveOn ℝ s w) :
    Convex ℝ (profileBody n s w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hw.1 hx.1 hy.1 ha hb hab,fun j => ?_⟩
  have q := hw.2 hx.1 hy.1 ha hb hab
  obtain ⟨x0,xw⟩ := hx.2 j
  obtain ⟨y0,yw⟩ := hy.2 j
  change 0 ≤ a*x j.succ+b*y j.succ ∧ a*x j.succ+b*y j.succ≤w (a*firstCoord x+b*firstCoord y)
  exact ⟨add_nonneg (mul_nonneg ha x0) (mul_nonneg hb y0),
    (add_le_add (mul_le_mul_of_nonneg_left xw ha) (mul_le_mul_of_nonneg_left yw hb)).trans q⟩

def fiberBox (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := Icc (fun _ => 0) (fun _ => t)
theorem fiberBox_mass (t : ℝ) : volume (fiberBox n t)=(ENNReal.ofReal t)^n := by simp [fiberBox,Real.volume_Icc_pi]

theorem body_projection (s : Set ℝ) (hs : MeasurableSet s) (w : ℝ→ℝ) (hw : Measurable w) :
    (volume.restrict (profileBody n s w)).map firstCoord =
      (volume.restrict s).withDensity (fun z => (ENNReal.ofReal (w z))^n) := by
  classical
  let e := (PiLp.homeomorph 2 (fun _ : Fin (n+1) => ℝ)).toMeasurableEquiv
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let eq := e.trans q
  have mp : MeasurePreserving eq volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).comp (PiLp.volume_preserving_ofLp _)
  ext t ht
  rw [Measure.map_apply first_meas ht,Measure.restrict_apply (first_meas ht),withDensity_apply _ ht,
    Measure.restrict_restrict ht]
  let A := {z : ℝ × (Fin n → ℝ) | z.1∈t∩s ∧ z.2∈fiberBox n (w z.1)}
  have eval (j : Fin n) : Measurable (fun z : ℝ × (Fin n → ℝ) => z.2 j) := (measurable_pi_apply j).comp measurable_snd
  have hA : MeasurableSet A := by
    change MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1∈t∩s ∧
      (∀ j,0≤z.2 j) ∧ (∀ j, z.2 j≤w z.1)}
    refine (measurable_fst (ht.inter hs)).inter ?_
    have region : {z : ℝ × (Fin n → ℝ) | (∀ j,0≤z.2 j) ∧ ∀ j,z.2 j≤w z.1} =
        (⋂ j, {z | 0≤z.2 j}) ∩ (⋂ j, {z | z.2 j≤w z.1}) := by ext; simp
    change MeasurableSet {z : ℝ × (Fin n → ℝ) | (∀ j,0≤z.2 j) ∧ ∀ j,z.2 j≤w z.1}
    rw [region];apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun (j : Fin n) => measurableSet_le measurable_const (eval j)
    · exact MeasurableSet.iInter fun (j : Fin n) => measurableSet_le (eval j) (hw.comp measurable_fst)
  have hset : firstCoord ⁻¹' t ∩ profileBody n s w = eq ⁻¹' A := by
    ext x
    change (x 0∈t ∧ x 0∈s ∧ ∀ j : Fin n,0≤x j.succ ∧ x j.succ≤w (x 0)) ↔
      (x 0∈t∩s ∧ (∀ j : Fin n,0≤x j.succ) ∧ ∀ j : Fin n,x j.succ≤w (x 0))
    simp only [mem_inter_iff,forall_and];tauto
  rw [hset,mp.measure_preimage hA.nullMeasurableSet,Measure.prod_apply hA,←lintegral_indicator (ht.inter hs)]
  apply lintegral_congr;intro z
  by_cases h : z∈t∩s
  · have h' : Prod.mk z ⁻¹' A=fiberBox n (w z) := by ext y; change (z∈t∩s ∧ y∈fiberBox n (w z)) ↔ _; simp only [h,true_and,false_and,mem_empty_iff_false]
    rw [h',fiberBox_mass,indicator_of_mem h]
  · have h' : Prod.mk z ⁻¹' A=∅ := by ext y; change (z∈t∩s ∧ y∈fiberBox n (w z)) ↔ _; simp only [h,true_and,false_and,mem_empty_iff_false]
    rw [h',measure_empty,indicator_of_notMem h]

end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
variable {n : ℕ}

def profileDensity (n : ℕ) (s : Set ℝ) (w : ℝ→ℝ) (q c : ℝ) : Space n → ℝ :=
  (profileBody n s w).indicator (fun x => exp (-(q*firstCoord x))/c)
def profileMarginal (n : ℕ) (s : Set ℝ) (w : ℝ→ℝ) (q c : ℝ) : ℝ → ℝ :=
  s.indicator (fun z => exp (-(q*z))*(max (w z) 0)^n/c)

theorem weighted_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {g : α→β} (hg : Measurable g) {f : β→ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext1 s hs; rw [Measure.map_apply hg hs,withDensity_apply _ (hg hs),withDensity_apply _ hs,setLIntegral_map hs hf hg]
  rfl

theorem profile_law {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ → ℝ} (hw : Measurable w)
    (q : ℝ) {c : ℝ} (hc : 0<c) :
    (densityMeasure (profileDensity n s w q c)).map firstCoord =
      densityMeasure (profileMarginal n s w q c) := by
  classical
  let f (z : ℝ) := ENNReal.ofReal (exp (-(q*z))/c)
  have hf : Measurable f := by unfold f; fun_prop
  have hi {T : Type} [MeasureSpace T] (S : Set T) (mS : MeasurableSet S) (g : T→ℝ) :
      densityMeasure (S.indicator g) = (volume.restrict S).withDensity (fun x => ENNReal.ofReal (g x)) := by
    unfold densityMeasure
    rw [←withDensity_indicator mS]
    congr 1
    funext x;by_cases h : x∈S <;> simp [h,ENNReal.ofReal]
  rw [profileDensity,hi _ (body_meas hs hw)]
  change ((volume.restrict _).withDensity (f ∘ firstCoord)).map firstCoord = _
  rw [weighted_image _ first_meas hf,body_projection _ hs _ hw,←withDensity_mul _ (by fun_prop) hf,profileMarginal,hi _ hs]
  congr 1; funext x
  simp only [Pi.mul_apply,f,div_eq_mul_inv,ENNReal.ofReal_mul (exp_pos _).le,←mul_assoc]
  rw [ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (pow_nonneg (le_max_right _ _) _)),
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_pow (le_max_right _ _)]
  simp [ENNReal.ofReal_max,mul_comm]

theorem profile_source {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ→ℝ} (hw : Measurable w)
    (hconc : ConcaveOn ℝ s w) (q : ℝ) {c : ℝ} (hc : 0<c)
    (prob : IsProbabilityMeasure (densityMeasure (profileMarginal n s w q c)))
    (int : Integrable id (densityMeasure (profileMarginal n s w q c))) :
    ∃ src : InformationSource n,
      src.law.toMeasure = (densityMeasure (profileMarginal n s w q c)).map
        (fun z => q*(z-∫ v,v ∂densityMeasure (profileMarginal n s w q c))/sqrt (dim n)) := by
  classical
  let f := profileDensity n s w q c
  let μ := densityMeasure f
  let ν := densityMeasure (profileMarginal n s w q c)
  have law : μ.map firstCoord=ν := profile_law hs hw q hc
  haveI : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun m : Measure ℝ => m univ) law
    simpa [Measure.map_apply first_meas .univ,ν] using H⟩
  have hi : Integrable (firstCoord (n:=n)) μ := by
    change Integrable id ν at int
    rw [←law] at int
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable id (μ.map firstCoord)) first_meas.aemeasurable).mp int
  have body : {x | 0<f x}=profileBody n s w := by
    ext x;by_cases h : x∈profileBody n s w <;> simp [f,profileDensity,h,div_pos (exp_pos _) hc]
  have aff (x) (hx : x∈profileBody n s w) : information f x=q*firstCoord x+log c := by
    simp [information,f,profileDensity,hx,Real.log_div (exp_pos _).ne' hc.ne',Real.log_exp];ring
  have fm : Measurable f := by
    apply Measurable.indicator _ (body_meas hs hw)
    exact ((measurable_const.mul first_meas).neg.exp).div_const _
  have nn (x) : 0≤f x := indicator_nonneg (fun _ _ => (div_pos (exp_pos _) hc).le) _
  have af : information f =ᵐ[μ] fun x => q*firstCoord x+log c := by
    apply (ae_withDensity_iff (fm.real_toNNReal.coe_nnreal_ennreal)).2
    filter_upwards with x hx
    apply aff x
    rw [←body]; change 0<f x; by_contra! h; have eq := le_antisymm h (nn x); simp [eq] at hx
  have fint : Integrable (information f) μ := ((hi.const_mul q).add (integrable_const _)).congr af.symm
  have cv : ConvexOn ℝ {x | 0<f x} (information f) := by
    rw [body]
    refine ConvexOn.congr ?_ (fun x h => (aff x h).symm)
    refine ⟨body_convex hconc,?_⟩
    intro x hx y hy a b ha hb hab
    change q*(a*firstCoord x+b*firstCoord y)+log c ≤ a*(q*firstCoord x+log c)+b*(q*firstCoord y+log c)
    nlinarith only [congrArg (fun r : ℝ => r*log c) hab]
  let src : InformationSource n := ⟨f,fm,nn,inferInstance,cv,fint⟩
  refine ⟨src,?_⟩
  have mean : ∫x,information f x ∂μ = q*(∫z,z ∂ν)+log c := by
    rw [integral_congr_ae af,integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul,←law,integral_map first_meas.aemeasurable (by fun_prop)]
  let g (z : ℝ) := q*(z-∫ v,v ∂ν)/sqrt (dim n)
  have C : src.centered =ᵐ[μ] g ∘ firstCoord := by
    filter_upwards [af] with x h
    change (information f x-(∫y, information f y ∂μ))/sqrt (dim n)=_
    rw [h,mean]; dsimp [g];ring
  change μ.map src.centered = ν.map g
  rw [Measure.map_congr C,←Measure.map_map (by unfold g;fun_prop) first_meas,law]

end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

def massOf (p : ℝ→ℝ) := ∫ z,p z
def meanOf (p : ℝ→ℝ) := (∫ z,z*p z)/massOf p
def normalizedDensity (p : ℝ→ℝ) (z : ℝ) := p z / massOf p
def centeredMeasure (p : ℝ→ℝ) (a : ℝ) :=
  (densityMeasure (normalizedDensity p)).map (fun z => a*(z-meanOf p))

theorem normalized_probability {p : ℝ→ℝ} (hp : Measurable p) (nn : ∀z,0≤p z)
    (pos : 0<massOf p) : IsProbabilityMeasure (densityMeasure (normalizedDensity p)) := by
  have f := hp.div_const (massOf p)
  have eq := density_integral (ρ:=normalizedDensity p) f (fun z => div_nonneg (nn z) pos.le) (fun _ => 1)
  simp only [normalizedDensity,mul_one,integral_div,integral_const,smul_eq_mul] at eq
  apply isProbabilityMeasure_iff_real.mpr
  simpa [massOf,div_self (show (∫z,p z)≠0 from pos.ne')] using eq

theorem normalized_mean {p : ℝ→ℝ} (hp : Measurable p) (nn : ∀z,0≤p z) (pos : 0<massOf p) :
    ∫ z,z ∂densityMeasure (normalizedDensity p) = meanOf p := by
  rw [density_integral (ρ:=normalizedDensity p) (hp.div_const _) (fun z => div_nonneg (nn z) pos.le)]
  unfold meanOf normalizedDensity; rw [←integral_div]
  apply integral_congr_ae;filter_upwards with z;ring

theorem centered_test (φ : BoundedContinuousFunction ℝ ℝ) {p : ℝ→ℝ} (hp : Measurable p)
    (nn : ∀z,0≤p z) (pos : 0<massOf p) (a : ℝ) :
    ∫ z, φ z ∂centeredMeasure p a = (∫ z,p z*φ (a*(z-meanOf p)))/massOf p := by
  rw [centeredMeasure,integral_map (by fun_prop) φ.continuous.aestronglyMeasurable,
    density_integral (ρ:=normalizedDensity p) (hp.div_const _) (fun z => div_nonneg (nn z) pos.le),←integral_div]
  apply integral_congr_ae;filter_upwards with z;unfold normalizedDensity;ring

/-- Dominated convergence simultaneously controls the means, normalization and
weak convergence of the centered measures. Only the final indices need positive mass. -/
theorem centered_convergence {P : ℕ → ℝ→ℝ} {p B : ℝ→ℝ} {a : ℕ→ℝ}
    (meas : ∀ n,Measurable (P n)) (nn : ∀ n z,0≤P n z) (bnd : ∀ n z,P n z ≤ B z)
    (integr : Integrable B) (weighted : Integrable (fun z => |z| * B z))
    (limit : ∀z,Tendsto (fun n=>P n z) atTop (𝓝 (p z))) (mp : Measurable p)
    (pp : 0<massOf p) (ha : Tendsto a atTop (𝓝 1)) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ z,φ z ∂centeredMeasure (P n) (a n)) atTop (𝓝 (∫ z,φ z ∂centeredMeasure p 1)) := by
  have nnp z : 0≤p z := ge_of_tendsto' (limit z) (fun n => nn n z)
  have zm : Tendsto (fun n=>massOf (P n)) atTop (𝓝 (massOf p)) :=
    tendsto_integral_of_dominated_convergence B (fun n=>(meas n).aestronglyMeasurable) integr
      (fun n => ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (nn n z)] using bnd n z)) (ae_of_all _ limit)
  have mom := tendsto_integral_of_dominated_convergence (F:=fun n z => z*P n z) (fun z => |z| * B z)
    (fun n => (measurable_id.mul (meas n)).aestronglyMeasurable) weighted
    (fun n => ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_mul, abs_of_nonneg (nn n z)] using (mul_le_mul_of_nonneg_left (bnd n z) (abs_nonneg z))))
    (ae_of_all _ fun z => (limit z).const_mul z)
  have means : Tendsto (fun n=>meanOf (P n)) atTop (𝓝 (meanOf p)) := mom.div zm pp.ne'
  have labs (n) : Measurable (fun z => P n z*φ (a n*(z-meanOf (P n)))) :=
    (meas n).mul (φ.continuous.measurable.comp (measurable_const.mul (measurable_id.sub_const _)))
  have numer := tendsto_integral_of_dominated_convergence (F:=fun n z=>P n z*φ (a n*(z-meanOf (P n))))
    (fun z=>B z*‖φ‖) (fun n=>(labs n).aestronglyMeasurable) (integr.mul_const _)
    (fun n => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn n z)]
      exact mul_le_mul (bnd n z) (φ.norm_coe_le_norm _) (abs_nonneg _) ((nn n z).trans (bnd n z)))
    (ae_of_all _ fun z => (limit z).mul (φ.continuous.continuousAt.tendsto.comp (ha.mul (tendsto_const_nhds.sub means))))
  rw [centered_test φ mp nnp pp]
  apply (numer.div zm pp.ne').congr'
  filter_upwards [zm.eventually_const_lt pp] with n hn
  exact (centered_test φ (meas n) (nn n) hn _).symm

theorem weak_limit_diagonal {u : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : ∀ᶠ n in atTop, WeakInfoLimit (u n)) (hu : Tendsto u atTop (𝓝 μ)) : WeakInfoLimit μ := by
  classical
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure ℝ)
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have pick (n : ℕ) : ∃ (d : ℕ) (s : InformationSource d), n ≤ d ∧ dist s.law (u (n+k)) < 1/((n:ℝ)+1) := by
    obtain ⟨d,s,hd,hs⟩ := hk (n+k) (Nat.le_add_left ..)
    obtain ⟨m,hm,hs'⟩ := ((hd.eventually_ge_atTop n).and (Metric.tendsto_nhds.mp hs _ (by positivity : 0<1/((n:ℝ)+1)))).exists
    exact ⟨d m,s m,hm,hs'⟩
  choose d s hd hs using pick
  refine ⟨d,s,tendsto_atTop_mono hd tendsto_id,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg) (fun n => (dist_triangle _ (u (n+k)) _).trans (add_le_add_left (hs n).le _)) _
  simpa only [zero_add,Function.comp_apply] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).add
    (tendsto_iff_dist_tendsto_zero.mp (hu.comp (tendsto_add_atTop_nat k)))

end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology

def unitBody (n : ℕ) : Set (Space n) :=
  (WithLp.ofLp : Space n → Fin (n+1) → ℝ) ⁻¹' Icc (fun _ => 0) (fun _ => 1)
theorem unitBody_measurable (n : ℕ) : MeasurableSet (unitBody n) :=
  (PiLp.continuous_ofLp ..).measurable measurableSet_Icc
theorem unitBody_mass (n : ℕ) : volume (unitBody n)=1 := by
  rw [unitBody,(PiLp.volume_preserving_ofLp (Fin (n+1))).measure_preimage
    measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi]
  simp
theorem unitBody_convex (n : ℕ) : Convex ℝ (unitBody n) :=
  (convex_Icc _ _).linear_preimage ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toLinearEquiv.toLinearMap)

def unitLawSource (n : ℕ) : InformationSource n := by
  classical
  let f := (unitBody n).indicator (fun _ => (1:ℝ))
  have info : information f = fun _ => 0 := by
    funext x; by_cases h : x∈unitBody n <;> simp [information,f,h]
  have body : {x | 0<f x} = unitBody n := by
    ext x; by_cases h : x∈unitBody n <;> simp [f,h]
  have eq : densityMeasure f = volume.restrict (unitBody n) := by
    unfold densityMeasure
    rw [←withDensity_indicator_one (μ:=volume) (unitBody_measurable n)]
    congr 1;funext x;by_cases h : x∈unitBody n <;> simp [f,h]
  refine ⟨f,measurable_const.indicator (unitBody_measurable n),fun _ => indicator_nonneg (fun _ _=>zero_le_one) _,?_,?_,?_⟩
  · exact ⟨by rw [eq,Measure.restrict_apply_univ,unitBody_mass]⟩
  · rw [info,body]; exact convexOn_const 0 (unitBody_convex n)
  · rw [info]; exact integrable_zero _ _ _

theorem unitLaw_centered (n : ℕ) : (unitLawSource n).centered = fun _ => 0 := by
  classical
  have h : information (unitLawSource n).density = fun _ => 0 := by
    funext x; by_cases hx : x∈unitBody n <;> simp [unitLawSource,information,hx]
  funext x; simp [InformationSource.centered,h]

theorem zero_information_limit : WeakInfoLimit (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ) := by
  refine ⟨id,unitLawSource,tendsto_id,?_⟩
  have same (n : ℕ) : (unitLawSource n).law = (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply Subtype.ext
    letI := (unitLawSource n).probability
    change (densityMeasure (unitLawSource n).density).map _ = Measure.dirac 0
    rw [unitLaw_centered,Measure.map_const]
    simp
  change Tendsto (fun n => (unitLawSource n).law) atTop _
  simp_rw [same]
  exact tendsto_const_nhds
end InformationFluctuations
end

section
namespace InformationFluctuations
open Real Filter Set MeasureTheory Topology

def targetProfile (s : Set ℝ) (H : ℝ→ℝ) : ℝ→ℝ := s.indicator (fun z=>exp (H z-z^2/2))

theorem center_prob {p : ℝ→ℝ} (mp : Measurable p) (pn : ∀z,0≤p z) (pp : 0<massOf p) (a : ℝ) :
    IsProbabilityMeasure (centeredMeasure p a) := by
  letI := normalized_probability mp pn pp
  unfold centeredMeasure; infer_instance

theorem scaling_limit : Tendsto (fun n => rootDim n/sqrt (dim (n+1))) atTop (𝓝 1) := by
  have base : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp base
  have rat : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub inv
    rw [sub_zero] at h
    apply h.congr; intro n; field_simp [show (n:ℝ)+2≠0 by positivity];ring
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp rat
  rw [Real.sqrt_one] at h
  apply h.congr;intro n
  simp only [Function.comp_apply,rootDim,dim,Nat.cast_succ,Real.sqrt_div (by positivity : 0≤(n:ℝ)+1)]
  ring_nf

theorem bounded_profile_realizable {s : Set ℝ} (hs : MeasurableSet s) {H : ℝ→ℝ}
    (hm : Measurable H) (hc : ConcaveOn ℝ s H) {L M : ℝ} (bd : s⊆Icc (-L) L)
    (upper : ∀z∈s,H z≤M) (pos : 0<massOf (targetProfile s H)) :
    ∃ μ : ProbabilityMeasure ℝ, μ.toMeasure=centeredMeasure (targetProfile s H) 1 ∧ WeakInfoLimit μ := by
  classical
  let p := targetProfile s H
  let P (n : ℕ) := s.indicator (profileWeight n H)
  let B := (Icc (-L) L).indicator (fun _ => exp M)
  have Bint : Integrable B := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C:=exp M) measure_Icc_lt_top.ne)
  have Bwt : Integrable (fun z => |z| * B z) := by
    apply (Bint.const_mul L).mono' (by dsimp [B];fun_prop (disch:=measurability))
    apply ae_of_all;intro z;by_cases hz : z∈Icc (-L) L
    · simpa [B,hz,abs_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr hz) (exp_pos M).le
    · simp [B,hz]
  have pm : Measurable p := Measurable.indicator (by fun_prop) hs
  have pn (z) : 0≤p z := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have mw (n) : Measurable (profileWidth n H) := by unfold profileWidth;fun_prop
  have mP (n) : Measurable (P n) := by apply Measurable.indicator _ hs; unfold profileWeight;fun_prop
  have nP (n z) : 0≤P n z := by
    apply indicator_nonneg _ z; intro x _;unfold profileWeight;positivity
  have bP (n z) : P n z≤B z := by
    by_cases hz : z∈s
    · simpa [P,B,hz,bd hz] using (profile_weight_bound n H z).trans (exp_le_exp.mpr (upper z hz))
    · simp [P,B,hz];exact indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have limP z : Tendsto (fun n=>P n z) atTop (𝓝 (p z)) := by
    by_cases hz : z∈s <;> simp only [P,p,targetProfile,indicator_apply,if_pos,if_neg,hz]
    · exact profile_weight_limit H z
    · exact tendsto_const_nhds
  have masses : Tendsto (fun n=>massOf (P n)) atTop (𝓝 (massOf p)) :=
    tendsto_integral_of_dominated_convergence B (fun n=>(mP n).aestronglyMeasurable) Bint
      (fun n => ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (nP n z)] using bP n z) (ae_of_all _ limP)
  let μ : ProbabilityMeasure ℝ := ⟨centeredMeasure p 1,center_prob pm pn pos _⟩
  let scale n := rootDim n/sqrt (dim (n+1))
  have choose_src (n) (hn : 0<massOf (P n)) : ∃ src : InformationSource (n+1),
      src.law.toMeasure = centeredMeasure (P n) (scale n) := by
    have cv : ConcaveOn ℝ s (profileWidth n H) := by
      refine ⟨hc.1,?_⟩;intro x hx y hy a b ha hb hab
      have h := mul_le_mul_of_nonneg_left (hc.2 hx hy ha hb hab) (sq_nonneg (shortStep n))
      change _ ≤ 1+shortStep n*(a*x+b*y)+(shortStep n)^2*H (a*x+b*y)
      dsimp [profileWidth] at *;nlinarith only [h,hab]
    have same : profileMarginal (n+1) s (profileWidth n H) (rootDim n) (massOf (P n))=normalizedDensity (P n) := by
      funext z;by_cases hz : z∈s <;> simp [profileMarginal,normalizedDensity,P,profileWeight,hz]
    have prob := normalized_probability (mP n) (nP n) hn
    have int : Integrable id (densityMeasure (normalizedDensity (P n))) := by
      rw [density_integrable (ρ:=normalizedDensity (P n)) ((mP n).div_const _) (fun z => div_nonneg (nP n z) hn.le)]
      have b : Integrable (fun z => z*P n z) := Bwt.mono' (measurable_id.mul (mP n)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nP n z)] using mul_le_mul_of_nonneg_left (bP n z) (abs_nonneg z))
      apply (b.div_const (massOf (P n))).congr; filter_upwards with z; unfold normalizedDensity;dsimp;ring
    obtain ⟨src,Hsrc⟩ := profile_source hs (mw n) cv (rootDim n) hn (same.symm ▸ prob) (same.symm ▸ int)
    refine ⟨src,?_⟩
    rw [same,normalized_mean (mP n) (nP n) hn] at Hsrc
    rw [Hsrc,centeredMeasure]
    congr 1;funext z;dsimp [scale];ring
  let src n := if hn : 0<massOf (P n) then (choose_src n hn).choose else unitLawSource (n+1)
  have ls : ∀ᶠ n in atTop,(src n).law.toMeasure = centeredMeasure (P n) (scale n) := by
    filter_upwards [masses.eventually_const_lt pos] with n hn
    simpa only [src,dif_pos hn] using (choose_src n hn).choose_spec
  refine ⟨μ,rfl,(fun n=>n+1),src,tendsto_add_atTop_nat 1,?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  apply (centered_convergence mP nP bP Bint Bwt limP pm pos scaling_limit φ).congr'
  filter_upwards [ls] with n hn;rw [←hn]

end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology

/-- Every centered Gaussian density times a log-concave factor occurs as a weak limit
of centered information content divided by the square root of dimension. -/
theorem realize_gaussian_factor {μ : ProbabilityMeasure ℝ} {p : ℝ→ℝ} (mp : Measurable p)
    (pn : ∀z,0≤p z) (hμ : μ.toMeasure=densityMeasure p) (int : Integrable id μ.toMeasure)
    (center : (∫ z,z ∂μ.toMeasure)=0) (cv : ConcaveOn ℝ {z | 0<p z} (fun z => log (p z)+z^2/2)) :
    WeakInfoLimit μ := by
  classical
  let s := {z | 0<p z}
  let H := fun z => log (p z)+z^2/2
  let S (n : ℕ) := s∩Icc (-(n:ℝ)) n
  let V (n : ℕ) (z : ℝ) := min (H z) (n:ℝ)
  let f n := targetProfile (S n) (V n)
  have ms : MeasurableSet s := measurableSet_lt measurable_const mp
  have mS n : MeasurableSet (S n) := ms.inter measurableSet_Icc
  have mH : Measurable H := by unfold H;fun_prop
  have mV n : Measurable (V n) := mH.min measurable_const
  have mf n : Measurable (f n) := (by unfold f targetProfile;fun_prop (disch:=exact mS n))
  have nf n z : 0≤f n z := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hin z (hz : z∈s) : exp (H z-z^2/2) = p z := by simp [H,exp_log hz]
  have bf n z : f n z≤p z := by
    by_cases h : z∈S n
    · change (S n).indicator _ z ≤ _; rw [indicator_of_mem h,←hin z h.1]
      exact exp_le_exp.mpr (sub_le_sub_right (min_le_left _ _) _)
    · simpa [f,targetProfile,h] using pn z
  have tf z : Tendsto (fun n=>f n z) atTop (𝓝 (p z)) := by
    apply tendsto_const_nhds.congr'
    by_cases hz : z∈s
    · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |z|,
        (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (H z)] with n hn hu
      have h : z∈S n := ⟨hz,abs_le.mp hn⟩
      simp only [f,targetProfile,indicator_of_mem h,V,min_eq_left hu,hin z hz]
    · have h0 : p z=0 := le_antisymm (not_lt.mp hz) (pn z)
      filter_upwards with n
      have h : z∉S n := fun h => hz h.1
      simp [f,targetProfile,h,h0]
  have mass : massOf p=1 := by
    have h := density_integral (ρ:=p) mp pn (fun _=>1)
    rw [←hμ] at h; simpa [massOf] using h.symm
  have ip : Integrable p := Integrable.of_integral_ne_zero (show massOf p≠0 by rw [mass];norm_num)
  have iz : Integrable (fun z=>p z*z) := (density_integrable mp pn id).mp (hμ ▸ int)
  have iw : Integrable (fun z=>|z| * p z) := by
    simpa only [abs_mul,abs_of_nonneg (pn _),mul_comm] using iz.abs
  have means : meanOf p=0 := by
    rw [meanOf,mass,div_one,←center,hμ,density_integral mp pn]
    apply integral_congr_ae;filter_upwards with z;ring
  have exactμ : centeredMeasure p 1 = μ.toMeasure := by
    simp only [centeredMeasure,means,sub_zero,one_mul,show normalizedDensity p=p from by funext z;simp [normalizedDensity,mass]]
    simpa using hμ.symm
  have masses : Tendsto (fun n=>massOf (f n)) atTop (𝓝 1) := by
    rw [←mass]
    exact tendsto_integral_of_dominated_convergence p (fun n=>(mf n).aestronglyMeasurable) ip
      (fun n=>ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (nf n z)] using bf n z)) (ae_of_all _ tf)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (masses.eventually_const_lt zero_lt_one)
  have positive (n : ℕ) : 0<massOf (f (n+k)) := hk _ (Nat.le_add_left ..)
  let u (n : ℕ) : ProbabilityMeasure ℝ := ⟨centeredMeasure (f (n+k)) 1,
    center_prob (mf _) (nf _) (positive n) 1⟩
  have realz (n : ℕ) : WeakInfoLimit (u n) := by
    let j := n+k
    have hj : 0<massOf (f j) := positive n
    have cS : Convex ℝ (S j) := cv.1.inter (convex_Icc _ _)
    have cc : ConcaveOn ℝ (S j) (V j) := ((cv.subset inter_subset_left cS).inf (concaveOn_const _ cS))
    obtain ⟨v,eq,ok⟩ := bounded_profile_realizable (mS j) (mV j) cc inter_subset_right (fun z _ => min_le_right _ _) hj
    have he : v=u n := Subtype.ext eq
    rwa [←he]
  apply weak_limit_diagonal (Eventually.of_forall realz)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr;intro φ
  have h:=centered_convergence mf nf bf ip iw tf mp (by rw [mass];norm_num) (a:=fun _=>1) tendsto_const_nhds φ
  rw [exactμ] at h
  exact h.comp (tendsto_add_atTop_nat k)

/-- Realization includes the degenerate law and extended-real convex potentials
with arbitrary interval domains. -/
theorem limit_target_realizable {μ : ProbabilityMeasure ℝ} (h : LimitTarget μ) : WeakInfoLimit μ := by
  obtain h | ⟨p,mp,pn,hm,hi,hz,hc⟩ := h
  · have eq : μ=(⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ) := Subtype.ext h
    exact eq ▸ zero_information_limit
  · exact realize_gaussian_factor mp pn hm hi hz hc
end InformationFluctuations
end

section
namespace InformationDensityLimits
open MeasureTheory Set Real Filter
open scoped Topology
structure Density (p : ℝ→ℝ) : Prop where
  nonneg : ∀ x,0≤p x
  integrable : Integrable p
  mass : (∫x,p x)=1
  shape : ConcaveOn ℝ {x|0<p x} (fun x=>log (p x))

variable {p : ℝ→ℝ} (d : Density p)
include d

theorem density_segment {x y c : ℝ} (hc : 0<c) (hx : c≤p x) (hy : c≤p y) {z : ℝ} (hz : z∈uIcc x y) :
    c≤p z := by
  have seg : z∈segment ℝ x y := by simpa [segment_eq_uIcc] using hz
  have px:=hc.trans_le hx
  have py:=hc.trans_le hy
  have pz : 0<p z := d.shape.1.segment_subset px py seg
  apply (Real.log_le_log_iff hc pz).mp
  exact (le_min (Real.log_le_log hc hx) (Real.log_le_log hc hy)).trans (d.shape.ge_on_segment px py seg)

theorem density_rectangle {x y c : ℝ} (hc : ∀z∈uIcc x y,c≤p z) : c*|y-x|≤1 := by
  have h:=setIntegral_ge_of_const_le_real measurableSet_uIcc (isCompact_uIcc.measure_ne_top) hc d.integrable.integrableOn
  rw [volume_real_interval] at h
  exact h.trans ((setIntegral_le_integral d.integrable (ae_of_all _ d.nonneg)).trans_eq d.mass)

theorem density_midpoint {x y : ℝ} (hx : 0<p x) (hy : 0<p y) :
    sqrt (p x*p y)≤p ((x+y)/2) := by
  have hm : 0<p ((x+y)/2) := by
    have h:=d.shape.1 hx hy (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
    change 0<p ((1/2)*x+(1/2)*y) at h
    rwa [show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring] at h
  have q:=d.shape.2 hx hy (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  simp only [smul_eq_mul] at q
  rw [show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring] at q
  apply (Real.log_le_log_iff (sqrt_pos.mpr (mul_pos hx hy)) hm).mp
  rw [Real.log_sqrt (mul_nonneg hx.le hy.le),Real.log_mul hx.ne' hy.ne']
  linarith

/-- A point of height at least m at distance at least δ from x bounds even a
potential spike at x. Integrate the lower bound along the nearer half-segment. -/
theorem density_height {x y m δ : ℝ} (hm : 0<m) (hd : 0<δ) (hy : m≤p y) (gap : δ≤|y-x|) :
    p x≤max m ((2/δ)^2/m) := by
  by_cases hx:p x≤m
  · exact hx.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  have pos:=hm.trans (lt_of_not_ge hx)
  let c:=sqrt (p x*m)
  have pc : 0<c := sqrt_pos.mpr (mul_pos pos hm)
  have cx : c≤p x := (Real.sqrt_le_iff).mpr ⟨pos.le,by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) pos.le]⟩
  have cm : c≤p ((x+y)/2) := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy pos.le)).trans (density_midpoint d pos (hm.trans_le hy))
  have rect:=density_rectangle d (x:=x) (y:=(x+y)/2) (fun z hz=>density_segment d pc cx cm hz)
  rw [show (x+y)/2-x=(y-x)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at rect
  have bound : c≤2/δ := (le_div_iff₀ hd).mpr (by nlinarith [mul_le_mul_of_nonneg_left gap pc.le])
  have square:=sq_sqrt (mul_nonneg pos.le hm.le)
  apply (le_div_iff₀ hm).mpr
  exact square.symm.le.trans (pow_le_pow_left₀ pc.le bound 2)

end InformationDensityLimits
end

section
namespace InformationDensityLimits
open MeasureTheory Real Set Filter InformationFluctuations
open scoped ENNReal Topology

theorem density_real_set {p : ℝ→ℝ} (mp : Measurable p) (np : ∀x,0≤p x) {S : Set ℝ} (ms : MeasurableSet S) :
    (densityMeasure p).real S=∫x in S,p x := by
  rw [←setIntegral_one_eq_measureReal,densityMeasure,setIntegral_withDensity_eq_setIntegral_smul₀ mp.real_toNNReal.aemeasurable _ ms]
  simp [NNReal.smul_def,Real.coe_toNNReal,np]

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
  (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀ n,(ν n : Measure ℝ)=densityMeasure (p n))
  (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n))
include weak law dens mp

theorem weak_anchor {a b : ℝ} (ab : a<b) (positive : 0<(μ : Measure ℝ) (Ioo a b)) :
    ∃ m : ℝ,0<m ∧ ∀ᶠ n in atTop,∃ z∈Ioo a b,m≤p n z := by
  let T:=Ioo a b
  let h:=(μ : Measure ℝ).real T/2
  have pos : 0<(μ : Measure ℝ).real T := ENNReal.toReal_pos positive.ne' (measure_ne_top (μ : Measure ℝ) T)
  have hp : 0<h := half_pos pos
  have ll : ENNReal.ofReal h<(μ : Measure ℝ) T := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℝ) T)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact pos)).mpr (half_lt_self pos)
  have ev := eventually_lt_of_lt_liminf (ll.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak isOpen_Ioo))
  refine ⟨h/(b-a),div_pos hp (sub_pos.mpr ab),?_⟩
  filter_upwards [ev] with n hn
  by_contra! small
  have lower : h<(ν n : Measure ℝ).real T := by
    simpa [Measure.real,ENNReal.toReal_ofReal hp.le] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top (ν n : Measure ℝ) T)).mpr hn
  rw [law,density_real_set (mp n) (dens n).nonneg isOpen_Ioo.measurableSet] at lower
  have upper := setIntegral_mono_on (dens n).integrable.integrableOn (integrableOn_const (μ:=volume) (s:=T) (measure_Ioo_lt_top.ne)) isOpen_Ioo.measurableSet (fun z hz=>(small z hz).le)
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo_of_le ab.le] at upper
  exact (not_lt_of_ge (upper.trans_eq (by field_simp))) lower

/-- Two separated intervals of positive limiting mass provide a common upper
bound, including at points that move with n. -/
theorem uniform_density_bound {a b c e : ℝ} (ab : a<b) (bc : b<c) (ce : c<e)
    (left : 0<(μ : Measure ℝ) (Ioo a b)) (right : 0<(μ : Measure ℝ) (Ioo c e)) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ n in atTop,∀ x,p n x≤M := by
  obtain ⟨u,hu,eu⟩:=weak_anchor weak law dens mp ab left
  obtain ⟨v,hv,ev⟩:=weak_anchor weak law dens mp ce right
  let m:=min u v
  let δ:=(c-b)/2
  have hm : 0<m := lt_min hu hv
  have hd : 0<δ := half_pos (sub_pos.mpr bc)
  refine ⟨max m ((2/δ)^2/m),hm.trans_le (le_max_left ..),?_⟩
  filter_upwards [eu,ev] with n ln rn
  obtain ⟨z,hz,hp⟩:=ln
  obtain ⟨w,hw,hq⟩:=rn
  intro x
  by_cases hx:x≤(b+c)/2
  · apply density_height (dens n) hm hd ((min_le_right ..).trans hq) (x:=x)
    exact (show δ≤w-x by dsimp [δ];linarith [hw.1]).trans (le_abs_self _)
  · apply density_height (dens n) hm hd ((min_le_left ..).trans hp) (x:=x)
    exact (show δ≤ -(z-x) by dsimp [δ];linarith [hz.2]).trans (neg_le_abs _)

end InformationDensityLimits
end

section
namespace InformationDensityLimits
open MeasureTheory Set Filter Real
open scoped Topology
theorem positive_log_distance {u v M : ℝ} (hu : 0<u) (hv : 0<v) (vu : v≤M) (uu : u≤M) :
    |u-v|≤M*|log u-log v| := by
  have forward {a b : ℝ} (pa : 0<a) (pb : 0<b) (ab : a≤b) (bm : b≤M) :
      b-a≤M*(log b-log a) := by
    have h:=Real.add_one_le_exp (log a-log b)
    rw [Real.exp_sub,Real.exp_log pa,Real.exp_log pb] at h
    have j:=(le_div_iff₀ pb).mp h
    have s:=mul_le_mul_of_nonneg_right bm (sub_nonneg.mpr (Real.log_le_log pa ab))
    nlinarith only [s,j]
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu h))]
    simpa only [neg_sub] using forward hu hv h vu
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv h))]
    exact forward hv hu h uu

/-- Bounds on a positive log-concave density on an interval give a uniform
Lipschitz bound on every interval a positive distance from its endpoints. -/
theorem interior_lipschitz {p : ℝ→ℝ} (d : Density p) {a b m M δ : ℝ} (hm : 0<m) (hd : 0<δ)
    (ha : m≤p a) (hb : m≤p b) (bound : ∀z,p z≤M) {x y : ℝ}
    (hx : x∈Icc (a+δ) (b-δ)) (hy : y∈Icc (a+δ) (b-δ)) :
    |p y-p x|≤M*((log M-log m)/δ)*|y-x| := by
  let K := (log M-log m)/δ
  have mM := ha.trans (bound a)
  have k0 : 0≤K := div_nonneg (sub_nonneg.mpr (Real.log_le_log hm mM)) hd.le
  have kd : K*δ=log M-log m := div_mul_cancel₀ _ hd.ne'
  have ordered {x y : ℝ} (ax : a+δ≤x) (xy : x<y) (yb : y≤b-δ) :
      |p y-p x|≤M*K*(y-x) := by
    have lax : a<x := by linarith
    have lyb : y<b := by linarith
    have ab := lax.le.trans (xy.le.trans lyb.le)
    have lower {w : ℝ} (aw : a≤w) (wb : w≤b) : m≤p w :=
      density_segment d hm ha hb (by rw [uIcc_of_le ab];exact ⟨aw,wb⟩)
    have px := hm.trans_le (lower lax.le (xy.le.trans lyb.le))
    have py := hm.trans_le (lower (lax.le.trans xy.le) lyb.le)
    let l (w : ℝ):=log (p w)
    have ul (w : ℝ) (pw : 0<p w) : l w≤log M := Real.log_le_log pw (bound _)
    have al : log m ≤ l a := Real.log_le_log hm ha
    have bl : log m ≤ l b := Real.log_le_log hm hb
    have left := d.shape.slope_anti_adjacent (hm.trans_le ha) py lax xy
    have right := d.shape.slope_anti_adjacent px (hm.trans_le hb) xy lyb
    change (l y-l x)/(y-x) ≤ (l x-l a)/(x-a) at left
    change (l b-l y)/(b-y) ≤ (l y-l x)/(y-x) at right
    have upper : (l x-l a)/(x-a)≤K := (div_le_iff₀ (sub_pos.mpr lax)).mpr (by
      nlinarith only [ul x px,al,kd,mul_nonneg k0 (show 0≤x-a-δ by linarith)])
    have low : -K≤(l b-l y)/(b-y) := (le_div_iff₀ (sub_pos.mpr lyb)).mpr (by
      nlinarith only [ul y py,bl,kd,mul_nonneg k0 (show 0≤b-y-δ by linarith)])
    have lip : |l y-l x|≤K*(y-x) := abs_le.mpr ⟨by linarith [(le_div_iff₀ (sub_pos.mpr xy)).mp (low.trans right)],
      (div_le_iff₀ (sub_pos.mpr xy)).mp (left.trans upper)⟩
    exact (positive_log_distance py px (bound x) (bound y)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left lip (hm.le.trans mM))
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact ordered hx.1 h hy.2
  · simp
  · rw [abs_sub_comm (p y),abs_of_nonpos (sub_nonpos.mpr h.le),neg_sub]
    exact ordered hy.1 h hx.2

end InformationDensityLimits
end

section
namespace InformationDensityLimits
open Set MeasureTheory Real Filter InformationFluctuations
open scoped ENNReal Topology

def bracket (μ : ProbabilityMeasure ℝ) := {x : ℝ|∃ a b c e : ℝ,
  a<b ∧ b<x ∧ x<c ∧ c<e ∧ 0<(μ : Measure ℝ) (Ioo a b) ∧ 0<(μ : Measure ℝ) (Ioo c e)}

theorem bracket_open (μ : ProbabilityMeasure ℝ) : IsOpen (bracket μ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a,b,c,e,ab,bx,xc,ce,l,r⟩
  filter_upwards [Ioo_mem_nhds bx xc] with z hz
  exact ⟨a,b,c,e,ab,hz.1,hz.2,ce,l,r⟩

theorem bracket_convex (μ : ProbabilityMeasure ℝ) : Convex ℝ (bracket μ) := by
  apply convex_iff_ordConnected.mpr
  constructor
  intro x hx y hy z hz
  obtain ⟨a,b,c,e,ab,bx,xc,ce,l,r⟩:=hx
  obtain ⟨f,g,h,i,fg,gy,yh,hi,l',r'⟩:=hy
  exact ⟨a,b,h,i,ab,bx.trans_le hz.1,hz.2.trans_lt yh,hi,l,r'⟩

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
  (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
  (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n))
include weak law

theorem dominated_open {M : ℝ} (above : ∀ᶠ n in atTop,∀ x,p n x≤M) (G : Set ℝ) (op : IsOpen G) :
    (μ : Measure ℝ) G≤ENNReal.ofReal M*volume G := by
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak op).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [above] with n hn
  rw [law,densityMeasure]
  have le : (volume.withDensity fun x=>ENNReal.ofReal (p n x))≤volume.withDensity (fun _=>ENNReal.ofReal M) :=
    withDensity_mono (ae_of_all _ (fun z=>ENNReal.ofReal_le_ofReal (hn z)))
  change (volume.withDensity (fun x=>ENNReal.ofReal (p n x))) G≤_
  exact (le G).trans_eq (by rw [withDensity_const];rfl)

theorem bound_no_atoms {M : ℝ} (hm : 0<M) (above : ∀ᶠ n in atTop,∀ x,p n x≤M) : NullSingletonClass (μ : Measure ℝ) := by
  constructor
  intro x
  by_contra h
  let z:=(μ : Measure ℝ).real {x}
  have hp : 0<z := ENNReal.toReal_pos h (measure_ne_top (μ : Measure ℝ) _)
  let r:=z/(4*M)
  have hr : 0<r := div_pos hp (mul_pos (by norm_num) hm)
  have op:=dominated_open weak law above (Ioo (x-r) (x+r)) isOpen_Ioo
  have sub : ({x} : Set ℝ)⊆Ioo (x-r) (x+r) := by simpa using (show x-r<x ∧ x<x+r by constructor <;> linarith)
  have le := (measure_mono (μ:=(μ : Measure ℝ)) sub).trans op
  rw [volume_Ioo,←ENNReal.ofReal_mul hm.le] at le
  have eq : M*(x+r-(x-r))=z/2 := by dsimp [r];field_simp;ring
  rw [eq] at le
  have last:=ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal (half_pos hp).le] at last
  exact (not_le_of_gt (half_lt_self hp)) last

include dens mp
theorem bracket_bounds {x : ℝ} (hx : x∈bracket μ) :
    ∃ (r m K : ℝ),0<r ∧ 0<m ∧ 0≤K ∧ ∀ᶠ n in atTop,
      (∀ z∈Icc (x-r) (x+r),m≤p n z) ∧
      (∀ z∈Icc (x-r) (x+r),|p n z-p n x|≤K*|z-x|) := by
  obtain ⟨a,b,c,e,ab,bx,xc,ce,L,R⟩:=hx
  obtain ⟨M,hM,up⟩:=uniform_density_bound weak law dens mp ab (bx.trans xc) ce L R
  obtain ⟨u,hu,lu⟩:=weak_anchor weak law dens mp ab L
  obtain ⟨v,hv,rv⟩:=weak_anchor weak law dens mp ce R
  let m:=min u v
  have hm : 0<m := lt_min hu hv
  let r:=min (x-b) (c-x)/2
  have hr : 0<r := half_pos (lt_min (sub_pos.mpr bx) (sub_pos.mpr xc))
  have bl : b+2*r≤x := by dsimp [r];linarith [min_le_left (x-b) (c-x)]
  have cr : x+2*r≤c := by dsimp [r];linarith [min_le_right (x-b) (c-x)]
  have mM : m≤M := by
    obtain ⟨n,⟨w,hw,hp⟩,hb⟩:=(lu.and up).exists
    exact (min_le_left ..).trans (hp.trans (hb w))
  refine ⟨r,m,M*((log M-log m)/r),hr,hm,mul_nonneg hM.le (div_nonneg (sub_nonneg.mpr (Real.log_le_log hm mM)) hr.le),?_⟩
  filter_upwards [lu,rv,up] with n l rr bound
  obtain ⟨w,hw,hpw⟩:=l
  obtain ⟨v',hv',hpv⟩:=rr
  have wa : m≤p n w := (min_le_left ..).trans hpw
  have vb : m≤p n v' := (min_le_right ..).trans hpv
  have middle (z : ℝ) (hz : z∈Icc (x-r) (x+r)) : z∈Icc (w+r) (v'-r) := by
    constructor <;> linarith [hw.2,hv'.1,hz.1,hz.2]
  constructor
  · intro z hz
    apply density_segment (dens n) hm wa vb
    rw [uIcc_of_le (hw.2.trans (bx.trans (xc.trans hv'.1))).le]
    have q:=middle z hz;exact ⟨by linarith [q.1],by linarith [q.2]⟩
  · intro z hz
    apply interior_lipschitz (dens n) hm hr wa vb bound _ (middle z hz)
    exact middle x ⟨by linarith,by linarith⟩

end InformationDensityLimits
end

section
namespace InformationDensityLimits
open MeasureTheory Set Filter Real InformationFluctuations
open scoped Topology ENNReal
theorem bracket_of_support {μ : ProbabilityMeasure ℝ} {u x v : ℝ}
    (hu : u∈(μ : Measure ℝ).support) (hv : v∈(μ : Measure ℝ).support) (ux : u<x) (xv : x<v) :
    x∈bracket μ := by
  let b:=(u+x)/2
  let c:=(x+v)/2
  have ub : u<b := by dsimp [b];linarith
  have bx : b<x := by dsimp [b];linarith
  have xc : x<c := by dsimp [c];linarith
  have cv : c<v := by dsimp [c];linarith
  refine ⟨u-1,b,c,v+1,by linarith,bx,xc,by linarith,?_,?_⟩
  · exact (Measure.mem_support_iff_forall u).mp hu _ (Ioo_mem_nhds (by linarith) ub)
  · exact (Measure.mem_support_iff_forall v).mp hv _ (Ioo_mem_nhds cv (by linarith))

theorem bracket_full {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)] :
    (μ : Measure ℝ) (bracket μ)ᶜ=0 := by
  let S:=(μ : Measure ℝ).support
  let lo:={x | IsLeast S x}
  let hi:={x | IsGreatest S x}
  have l : lo.Subsingleton := fun _ hx _ hy=>IsLeast.unique hx hy
  have r : hi.Subsingleton := fun _ hx _ hy=>IsGreatest.unique hx hy
  have sub : (bracket μ)ᶜ⊆Sᶜ∪(lo∪hi) := by
    intro x hx
    by_cases h:x∈S
    · apply Or.inr
      by_cases low:∃u∈S,u<x
      · right;refine ⟨h,?_⟩
        intro v hv
        by_contra! xv
        obtain ⟨u,hu,ux⟩:=low
        exact hx (bracket_of_support hu hv ux xv)
      · left;exact ⟨h,fun u hu=>le_of_not_gt fun ux=>low ⟨u,hu,ux⟩⟩
    · exact Or.inl h
  exact measure_mono_null sub (measure_union_null (Measure.measure_compl_support)
    ((l.countable.union r.countable).measure_zero _))

theorem dominated_measure {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    {M : ℝ} (above : ∀ᶠ n in atTop,∀x,p n x≤M) :
    (μ : Measure ℝ)≤(ENNReal.ofReal M) • volume := by
  let ρ : Measure ℝ := (ENNReal.ofReal M) • volume
  haveI : Measure.OuterRegular ρ := Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  intro S
  change (μ : Measure ℝ) S ≤ ρ S
  rw [S.measure_eq_iInf_isOpen ρ]
  exact le_iInf fun U=>le_iInf fun sub=>le_iInf fun op=>(measure_mono sub).trans (dominated_open weak law above U op)

theorem bracket_boundary_null {μ : ProbabilityMeasure ℝ} {M : ℝ} (hd : (μ : Measure ℝ)≤(ENNReal.ofReal M) • volume)
    {T : Set ℝ} (cv : Convex ℝ T) : (μ : Measure ℝ) (frontier T)=0 :=
  nonpos_iff_eq_zero.mp ((hd _).trans_eq (by simp [cv.addHaar_frontier volume]))

end InformationDensityLimits
end

section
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
end

section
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
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Filter
open scoped ENNReal
def exponentialKernel (u s : ℝ) : ℝ≥0∞ :=
  if u<s then ENNReal.ofReal (exp (u-s)) else 0
def exponentialLaw := volume.withDensity (exponentialKernel 0)

theorem kernel_meas : Measurable (Function.uncurry exponentialKernel) := by
  change Measurable (fun p : ℝ×ℝ => if p.1<p.2 then ENNReal.ofReal (exp (p.1-p.2)) else 0)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (measurable_fst.sub measurable_snd).exp.ennreal_ofReal measurable_const

theorem exp_prob : IsProbabilityMeasure exponentialLaw := by
  apply isProbabilityMeasure_iff.mpr
  rw [exponentialLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h : exponentialKernel 0=(Ioi (0:ℝ)).indicator (fun s=>ENNReal.ofReal (exp (-s))) := by
    funext s;by_cases h:0<s <;> simp [exponentialKernel,indicator_apply,h]
  rw [h,lintegral_indicator measurableSet_Ioi,←ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]
  · exact integrableOn_exp_neg_Ioi 0
  · exact ae_of_all _ fun _ => (exp_pos _).le

theorem translated_exponential (u : ℝ) :
    exponentialLaw.map (fun y => u+y) = volume.withDensity (exponentialKernel u) := by
  have h : (exponentialKernel u ∘ fun y => u+y)=exponentialKernel 0 := by
    funext y
    simp [exponentialKernel]
  have H := weighted_image (volume : Measure ℝ) (g:=fun y : ℝ => u+y) (f:=exponentialKernel u) (measurable_const.add measurable_id)
    (kernel_meas.comp (measurable_const.prodMk measurable_id) : Measurable (exponentialKernel u))
  rw [h,(measurePreserving_add_left volume u).map_eq] at H
  exact H

def levelAbove {E : Type*} (p : E→ℝ) (s : ℝ) := {x | exp (-s)<p x}

theorem exp_info_cancel {E : Type*} {p : E→ℝ} (nn : ∀x,0≤p x) (x : E) (s : ℝ) :
    ENNReal.ofReal (p x)*exponentialKernel (information p x) s =
      (levelAbove p s).indicator (fun _ => ENNReal.ofReal (exp (-s))) x := by
  classical
  by_cases h : p x=0
  · simp [h,levelAbove,not_lt_of_ge (exp_pos _).le]
  have pos := lt_of_le_of_ne (nn x) (Ne.symm h)
  have cmp : information p x<s ↔ x∈levelAbove p s := by
    change -log (p x)<s ↔ exp (-s)<p x
    rw [←lt_log_iff_exp_lt pos];constructor <;> intro hx <;> linarith
  by_cases hz : x∈levelAbove p s
  · rw [exponentialKernel,if_pos (cmp.mpr hz),indicator_of_mem hz,←ENNReal.ofReal_mul pos.le]
    congr 1
    rw [information,sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log pos]
    field_simp
  · simp [exponentialKernel,cmp,hz]

/-- The distribution of information plus an independent standard exponential has
density e⁻ˢ times the Lebesgue volume of the corresponding strict level set. -/
theorem smoothed_information {E : Type*} [MeasureSpace E] [SFinite (volume : Measure E)]
    {p : E→ℝ} (mp : Measurable p) (nn : ∀x,0≤p x) :
    ((densityMeasure p).prod exponentialLaw).map (fun z => information p z.1+z.2) =
      volume.withDensity (fun s => ENNReal.ofReal (exp (-s))*volume (levelAbove p s)) := by
  classical
  letI := exp_prob
  letI : SFinite (densityMeasure p) := by
    unfold densityMeasure;infer_instance
  have mU : Measurable (information p) := mp.log.neg
  have mF : Measurable (fun z : E×ℝ => information p z.1+z.2) := (mU.comp measurable_fst).add measurable_snd
  ext1 T hT
  rw [Measure.map_apply mF hT,Measure.prod_apply (mF hT),withDensity_apply _ hT]
  have inner (x : E) : exponentialLaw (Prod.mk x ⁻¹' ((fun z : E×ℝ=>information p z.1+z.2) ⁻¹' T)) =
      ∫⁻ s in T,exponentialKernel (information p x) s := by
    rw [←withDensity_apply _ hT,←translated_exponential,Measure.map_apply (by fun_prop : Measurable (fun y : ℝ => information p x+y)) hT];rfl
  simp_rw [inner]
  let f (x : E) (s : ℝ) := exponentialKernel (information p x) s
  have mf : Measurable (Function.uncurry f) := kernel_meas.comp ((mU.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap mf.aemeasurable]
  apply lintegral_congr;intro s
  change (∫⁻ x,exponentialKernel (information p x) s ∂(densityMeasure p)) = _
  rw [densityMeasure,lintegral_withDensity_eq_lintegral_mul _ (g:=fun x=>exponentialKernel (information p x) s) mp.real_toNNReal.coe_nnreal_ennreal
    (kernel_meas.comp (mU.prodMk measurable_const) : Measurable (fun x => exponentialKernel (information p x) s))]
  change (∫⁻ x, ENNReal.ofReal (p x)*exponentialKernel (information p x) s) = _
  simp_rw [exp_info_cancel nn]
  have ml : MeasurableSet (levelAbove p s) := measurableSet_lt measurable_const mp
  rw [lintegral_indicator ml,lintegral_const,Measure.restrict_apply_univ]

end InformationFluctuations
end

section
namespace IsotropicRadius
open Real Set MeasureTheory Finset
abbrev radius : ℝ := √3
def coordDensity := (Set.Icc (-radius) radius).indicator (fun _ : ℝ => (2*radius)⁻¹)
def cube (d : ℕ) := {x : Fin d→ℝ | ∀ i, x i∈Set.Icc (-radius) radius}
def density (d : ℕ) := (cube d).indicator (fun _ : Fin d→ℝ => ((2*radius)⁻¹)^d)
def euclideanNorm {d : ℕ} (x : Fin d→ℝ) := √(∑ i,(x i)^2)
def logConcave {d : ℕ} (f : (Fin d→ℝ)→ℝ) := ∀ (x y : Fin d→ℝ) (a b : ℝ), 0<a→0<b→a+b=1→
    (f x)^a*(f y)^b≤f (a • x+b • y)

theorem coord_moment (k : ℕ) :
    (∫ x : ℝ, x^k*coordDensity x)= (radius^(k+1)-(-radius)^(k+1))/(k+1)*(2*radius)⁻¹ := by
  have eq (x:ℝ) : x^k*coordDensity x=(Set.Icc (-radius) radius).indicator (fun y=>y^k*(2*radius)⁻¹) x := by
    by_cases hx : x∈Set.Icc (-radius) radius <;> simp [coordDensity,hx]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -radius≤radius by linarith [Real.sqrt_nonneg 3]),
    intervalIntegral.integral_mul_const,integral_pow]

theorem coord_moments : (∫ x,coordDensity x)=1 ∧ (∫ x : ℝ,x*coordDensity x)=0 ∧ (∫ x : ℝ,x^2*coordDensity x)=1 := by
  have R : 0<radius := by dsimp [radius];positivity
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  change radius^2=3 at s
  have a:=coord_moment 0
  have b:=coord_moment 1
  have c:=coord_moment 2
  norm_num at a b c
  constructor
  · rw [a];field_simp [R.ne'];ring
  constructor
  · exact b
  · rw [c];field_simp [R.ne'];nlinarith only [s]

theorem product_density {d : ℕ} (x : Fin d→ℝ) : density d x=∏ i,coordDensity (x i) := by
  classical
  by_cases hx : x∈cube d
  · rw [density,Set.indicator_of_mem hx]
    simp only [coordDensity,Set.indicator_of_mem (hx _)]
    simp
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp hx
    rw [density,Set.indicator_of_notMem hx,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coordDensity,hj])]
    
theorem cube_moment {d : ℕ} (k : Fin d→ℕ) :
    (∫ x : Fin d→ℝ, (∏ i, (x i)^(k i))*density d x)=∏ i,∫ x : ℝ,x^(k i)*coordDensity x := by
  simp_rw [product_density,←Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x=>x^(k i)*coordDensity x)

/-- Polynomial moments are absolutely integrable for every multi-index. -/
theorem integrable_moments {d : ℕ} (k : Fin d→ℕ) :
    Integrable (fun x : Fin d→ℝ=>(∏ i,(x i)^(k i))*density d x) := by
  have scalar (n : ℕ) : Integrable (fun x : ℝ=>x^n*coordDensity x) := by
    have eq : (fun x : ℝ=>x^n*coordDensity x)=(Set.Icc (-radius) radius).indicator (fun x=>x^n*(2*radius)⁻¹) := by
      funext x;by_cases hx:x∈Set.Icc (-radius) radius <;> simp [coordDensity,hx]
    rw [eq,integrable_indicator_iff measurableSet_Icc]
    exact (show Continuous (fun x : ℝ=>x^n*(2*radius)⁻¹) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [product_density,←Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i=>scalar (k i))

theorem cube_mass (d : ℕ) : (∫ x,density d x)=1 := by
  simpa [coord_moments.1] using (cube_moment (d:=d) fun _=>0)

theorem cube_mean {d : ℕ} (i : Fin d) : (∫ x : Fin d→ℝ, x i*density d x)=0 := by
  classical
  have eq (x : Fin d→ℝ) : (∏ j,(x j)^(if i=j then 1 else 0))=x i := by simp
  have h:=cube_moment (d:=d) (fun j=>if i=j then 1 else 0)
  simp_rw [eq] at h
  rw [h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coord_moments.2.1])]

theorem cube_covariance {d : ℕ} (i j : Fin d) :
    (∫ x : Fin d→ℝ,x i*x j*density d x)=if i=j then 1 else 0 := by
  classical
  let k:=fun l : Fin d=>(if i=l then 1 else 0)+(if j=l then 1 else 0)
  have eq (x : Fin d→ℝ) : (∏ l, (x l)^(k l))=x i*x j := by
    simp only [k,pow_add,Finset.prod_mul_distrib];simp
  have h:=cube_moment k
  simp_rw [eq] at h
  rw [h]
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    apply Finset.prod_eq_one
    intro l _
    by_cases hl:i=l <;> simp [k,hl,coord_moments.1,coord_moments.2.2]
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [k,Ne.symm hij,coord_moments.2.1])

theorem cube_closed (d : ℕ) : IsClosed (cube d) := by
  change IsClosed {x : Fin d→ℝ | ∀ i,x i∈Set.Icc (-radius) radius}
  rw [show {x : Fin d→ℝ | ∀ i,x i∈Set.Icc (-radius) radius}=(⋂ i,(fun x : Fin d→ℝ=>x i) ⁻¹' Set.Icc (-radius) radius) by ext x;simp]
  exact isClosed_iInter (f:=fun i=>(fun x : Fin d→ℝ=>x i) ⁻¹' Set.Icc (-radius) radius)
    (fun i=>isClosed_Icc.preimage (continuous_apply i))

theorem cube_convex (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Icc (-radius) radius) (hx i) (hy i) ha hb hab

theorem cube_regular (d : ℕ) : UpperSemicontinuous (density d) ∧ Measurable (density d) ∧
    (∀ x,0≤density d x) ∧ (∀ x,density d (-x)=density d x) ∧ logConcave (density d) := by
  have C : 0<((2*radius)⁻¹)^d := by dsimp [radius];positivity
  refine ⟨(cube_closed d).upperSemicontinuous_indicator C.le,measurable_const.indicator (cube_closed d).measurableSet,?_,?_,?_⟩
  · intro x;by_cases hx : x∈cube d <;> simp [density,hx,C.le]
  · have sym (x:Fin d→ℝ) (hx : x∈cube d) : -x∈cube d := by intro i;exact ⟨by simpa using neg_le_neg (hx i).2,by simpa using neg_le_neg (hx i).1⟩
    intro x
    by_cases hx : x∈cube d
    · simp [density,hx,sym x hx]
    · have hn : -x∉cube d := fun h=>hx (by simpa using sym (-x) h)
      simp [density,hx,hn]
  · intro x y a b ha hb hab
    have nn : 0≤density d (a • x+b • y) := by apply Set.indicator_nonneg;exact fun _ _=>C.le
    by_cases hx : x∈cube d
    · by_cases hy : y∈cube d
      · have hxy := cube_convex d hx hy ha.le hb.le hab
        simp only [density,Set.indicator_of_mem hx,Set.indicator_of_mem hy,Set.indicator_of_mem hxy,←Real.rpow_add C,hab,Real.rpow_one,le_refl]
      · simpa [density,hy,Real.zero_rpow hb.ne'] using nn
    · simpa [density,hx,Real.zero_rpow ha.ne'] using nn

/-- In every positive dimension the even, upper semicontinuous log-concave unit-covariance
probability density of the cube vanishes at a point of any prescribed radius above √3. -/
theorem sharpness (d : ℕ) (i : Fin d) (R : ℝ) (hR : radius<R) :
    UpperSemicontinuous (density d) ∧ Measurable (density d) ∧ (∀ x,0≤density d x) ∧
    (∀ x,density d (-x)=density d x) ∧ logConcave (density d) ∧
    (∫ x,density d x)=1 ∧ (∀ j, (∫ x : Fin d→ℝ,x j*density d x)=0) ∧
    (∀ j k, (∫ x : Fin d→ℝ,x j*x k*density d x)=if j=k then 1 else 0) ∧
    0<density d 0 ∧ ∃ x : Fin d→ℝ, euclideanNorm x=R ∧ density d x=0 := by
  obtain ⟨u,m,n,s,c⟩:=cube_regular d
  refine ⟨u,m,n,s,c,cube_mass d,cube_mean,cube_covariance,?_,?_⟩
  · have h0 : (0:Fin d→ℝ)∈cube d := fun j=>⟨by simp [radius],by simp [radius]⟩
    simp [density,h0,radius]
  · let x:=fun j : Fin d=>if i=j then R else 0
    refine ⟨x,?_,?_⟩
    · simp [euclideanNorm,x,Real.sqrt_sq (show 0≤R by linarith [Real.sqrt_nonneg 3])]
    · exact Set.indicator_of_notMem (fun h=> (not_le.mpr hR) (by simpa [x] using (h i).2)) _

/-- Coordinate sections of the product cube, parametrized by the translated d-plane coordinate. -/
def cubeSection (d k : ℕ) (x : Fin d→ℝ) := {z : Fin k→ℝ | (x,z)∈cube d ×ˢ cube k}

theorem cube_volume (d : ℕ) : volume (cube d)=ENNReal.ofReal (2*radius)^d := by
  have eq : cube d=Set.univ.pi (fun _ : Fin d=>Set.Icc (-radius) radius) := by
    ext x;simp only [cube,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
  rw [eq,volume_pi_pi]
  simp [Real.volume_Icc,two_mul,sub_neg_eq_add]

theorem section_sharpness (d k : ℕ) (i : Fin d) (R : ℝ) (hR : radius<R) :
    volume (cubeSection d k 0)=ENNReal.ofReal (2*radius)^k ∧
    ∃ x : Fin d→ℝ, euclideanNorm x=R ∧ cubeSection d k x=∅ ∧ volume (cubeSection d k x)=0 := by
  have h0 : (0:Fin d→ℝ)∈cube d := fun j=>⟨by simp [radius],by simp [radius]⟩
  have cs : cubeSection d k 0=cube k := by ext z;simp [cubeSection,h0]
  refine ⟨cs ▸ cube_volume k,?_⟩
  obtain ⟨x,hr,hx⟩:=(sharpness d i R hR).2.2.2.2.2.2.2.2.2
  have outside : x∉cube d := by
    intro h
    rw [density,Set.indicator_of_mem h] at hx
    exact (ne_of_gt (by dsimp [radius];positivity : 0<((2*radius)⁻¹)^d)) hx
  have cs' : cubeSection d k x=∅ := by ext z;simp [cubeSection,outside]
  exact ⟨x,hr,cs',by simp [cs']⟩

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real
variable {d : ℕ}
abbrev Coords (d : ℕ) := Fin d→ℝ
def fiber (i : Fin d) (K : Set (Coords d)) (x : Coords d) := {s : ℝ | update x i s∈K}
def steiner (i : Fin d) (K : Set (Coords d)) := {x : Coords d | ∃ a∈fiber i K x, ∃ b∈fiber i K x, x i=(a-b)/2}

theorem coord_update_combo (i : Fin d) (x y : Coords d) (u v a b : ℝ) :
    update (u • x+v • y) i (u*a+v*b) = u • update x i a+v • update y i b := by
  ext j;by_cases h:j=i <;> simp [h,Pi.smul_apply,smul_eq_mul,Function.update_of_ne]

theorem steiner_convex {i : Fin d} {K : Set (Coords d)} (hc : Convex ℝ K) : Convex ℝ (steiner i K) := by
  rintro x ⟨a,ha,b,hb,hi⟩ y ⟨c,hc',e,he,hj⟩ u v hu hv huv
  refine ⟨u*a+v*c,?_,u*b+v*e,?_,?_⟩
  · change update _ _ _∈K
    rw [coord_update_combo];exact hc ha hc' hu hv huv
  · change update _ _ _∈K
    rw [coord_update_combo];exact hc hb he hu hv huv
  · change u*x i+v*y i=_
    rw [hi,hj];ring

def agreeExcept (i : Fin d) (x y : Coords d) := ∀ j, j≠i→x j=y j

theorem agree_closed (i : Fin d) : IsClosed {p : Coords d×Coords d | agreeExcept i p.1 p.2} := by
  change IsClosed {p : Coords d×Coords d | ∀ j, j≠i→p.1 j=p.2 j}
  rw [show {p : Coords d×Coords d | ∀ j,j≠i→p.1 j=p.2 j}=⋂ j,{p : Coords d×Coords d | j≠i→p.1 j=p.2 j} by ext x;simp]
  apply isClosed_iInter;intro j
  by_cases h:j=i
  · simp [h]
  · simpa [h] using isClosed_eq ((continuous_apply j).comp continuous_fst) ((continuous_apply j).comp continuous_snd)

theorem steiner_compact {i : Fin d} {K : Set (Coords d)} (hk : IsCompact K) : IsCompact (steiner i K) := by
  let L:=(K ×ˢ K) ∩ {p : Coords d×Coords d | agreeExcept i p.1 p.2}
  let mid:= fun p : Coords d×Coords d=>update p.1 i ((p.1 i-p.2 i)/2)
  have heq : steiner i K=mid '' L := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,hi⟩
      refine ⟨(update x i a,update x i b),⟨⟨ha,hb⟩,?_⟩,?_⟩
      · intro j hj;simp [hj,update_of_ne]
      · ext j;by_cases h:j=i
        · subst j;simp [mid,hi]
        · simp [mid,update_of_ne h]
    · rintro ⟨⟨p,q⟩,⟨⟨hp,hq⟩,agreement⟩,rfl⟩
      refine ⟨p i,?_,q i,?_,?_⟩
      · simpa [fiber,mid] using hp
      · change update (update p i ((p i-q i)/2)) i (q i)∈K
        rw [update_idem]
        convert hq using 1
        ext j;by_cases h:j=i
        · simp [h]
        · exact (update_of_ne h ..).trans (agreement j h)
      · simp [mid]
  rw [heq]
  apply ((hk.prod hk).inter_right (agree_closed i)).image
  apply continuous_pi;intro j
  by_cases hj:j=i
  · subst j;simp [mid];fun_prop
  · simp [mid,update_of_ne hj];fun_prop

theorem fiber_compact {i : Fin d} {K : Set (Coords d)} (hk : IsCompact K) (x : Coords d) :
    IsCompact (fiber i K x) := by
  let slice:=K ∩ {z : Coords d | agreeExcept i z x}
  have closed : IsClosed {z : Coords d | agreeExcept i z x} :=
    (agree_closed i).preimage (continuous_id.prodMk continuous_const)
  have eq : fiber i K x=(fun z : Coords d=>z i) '' slice := by
    ext s;constructor
    · intro hs
      exact ⟨update x i s,⟨hs,fun j hj=>update_of_ne hj ..⟩,update_self ..⟩
    · rintro ⟨z,⟨hz,eq⟩,rfl⟩
      change update x i (z i)∈K
      convert hz using 1
      ext j;by_cases h:j=i
      · simp [h]
      · simp [update_of_ne h,eq j h]
  rw [eq];exact (hk.inter_right closed).image (continuous_apply i)

theorem fiber_convex {i : Fin d} {K : Set (Coords d)} (hc : Convex ℝ K) (x : Coords d) :
    Convex ℝ (fiber i K x) := by
  intro a ha b hb u v hu hv huv
  have sum : u • x+v • x=x := by rw [←add_smul,huv,one_smul]
  change update x i (u*a+v*b)∈K
  rw [←sum,coord_update_combo]
  exact hc ha hb hu hv huv

theorem fiber_steiner (i : Fin d) (K : Set (Coords d)) (x : Coords d) :
    fiber i (steiner i K) x = {s | ∃ a∈fiber i K x, ∃ b∈fiber i K x, s=(a-b)/2} := by
  ext s;simp [fiber,steiner]

theorem centered_interval (a b : ℝ) (hab : a≤b) :
    {s : ℝ | ∃ x∈Icc a b, ∃ y∈Icc a b, s=(x-y)/2}=Icc (-(b-a)/2) ((b-a)/2) := by
  ext s;constructor
  · rintro ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hs,hs'⟩
    by_cases pos : 0≤s
    · exact ⟨a+2*s,⟨by linarith,by linarith⟩,a,⟨le_rfl,hab⟩,by ring⟩
    · exact ⟨a,⟨le_rfl,hab⟩,a-2*s,⟨by linarith,by linarith⟩,by ring⟩

theorem fiber_volume {K : Set (Coords d)} (compact : IsCompact K) (conv : Convex ℝ K) (i : Fin d) (x : Coords d) :
    volume (fiber i (steiner i K) x)=volume (fiber i K x) := by
  rw [fiber_steiner]
  rcases (fiber i K x).eq_empty_or_nonempty with hempty|hne
  · simp [hempty]
  · have hI:=eq_Icc_of_connected_compact ⟨hne,(fiber_convex conv x).isPreconnected⟩ (fiber_compact compact x)
    have order:=csInf_le_csSup hne (fiber_compact compact x).bddBelow (fiber_compact compact x).bddAbove
    rw [hI,centered_interval _ _ order,Real.volume_Icc,Real.volume_Icc]
    congr 1;ring

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real

variable {n : ℕ}
abbrev insertCoord (i : Fin (n+1)) (s : ℝ) (x : Coords n) : Coords (n+1) := i.insertNth s x

theorem slice_integral {K : Set (Coords (n+1))} (compact : IsCompact K) (i : Fin (n+1))
    {g : Coords (n+1)→ℝ} (cont : Continuous g) :
    (∫ x in K,g x)=∫ y : Coords n,∫ s in fiber i K (insertCoord i 0 y), g (insertCoord i s y) := by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
  have hp:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>volume (α:=ℝ)) i).symm
  have hK := compact.isClosed.measurableSet
  have ht : Integrable (K.indicator g) := (integrable_indicator_iff hK).mpr (cont.continuousOn.integrableOn_compact compact)
  rw [←integral_indicator hK]
  change (∫ x,K.indicator g x ∂Measure.pi fun _=>volume)=_
  rw [←hp.integral_comp']
  let h := fun z : ℝ×Coords n=>K.indicator g (E.symm z)
  have hi : Integrable h (volume.prod volume) := (hp.integrable_comp_emb E.symm.measurableEmbedding).mpr ht
  change (∫ z,h z ∂volume.prod volume)=_
  rw [integral_prod_symm h hi]
  apply integral_congr_ae;filter_upwards with y
  rw [←integral_indicator (fiber_compact compact _).isClosed.measurableSet]
  apply integral_congr_ae;filter_upwards with s
  change K.indicator g (insertCoord i s y)=_
  by_cases hs:insertCoord i s y∈K
  · have hf:s∈fiber i K (insertCoord i 0 y) := by simpa only [fiber,Set.mem_setOf_eq,insertCoord,Fin.update_insertNth] using hs
    simp [hs,hf]
  · have hf:s∉fiber i K (insertCoord i 0 y) := by simpa only [fiber,Set.mem_setOf_eq,insertCoord,Fin.update_insertNth] using hs
    simp [hs,hf]

theorem slice_const_coord {K : Set (Coords (n+1))} (compact : IsCompact K) {i j : Fin (n+1)} (hne : j≠i)
    {g : ℝ→ℝ} (cont : Continuous g) :
    (∫ x in K,g (x j))=∫ y : Coords n, (volume.real (fiber i K (insertCoord i 0 y)))*g ((insertCoord i 0 y) j) := by
  rw [slice_integral compact i (g:=fun x=>g (x j)) (cont.comp (continuous_apply j))]
  apply integral_congr_ae;filter_upwards with y
  have same (s : ℝ) : insertCoord i s y j=insertCoord i 0 y j := by
    rw [show insertCoord i s y=update (insertCoord i 0 y) i s by exact (Fin.update_insertNth ..).symm,update_of_ne hne]
  simp_rw [same]
  simp [Measure.real,smul_eq_mul]

theorem steiner_integral_coord {K : Set (Coords (n+1))} (compact : IsCompact K) (conv : Convex ℝ K) {i j : Fin (n+1)}
    (hne : j≠i) {g : ℝ→ℝ} (cont : Continuous g) :
    (∫ x in steiner i K,g (x j))=∫ x in K,g (x j) := by
  rw [slice_const_coord (steiner_compact compact) hne cont,slice_const_coord compact hne cont]
  simp only [Measure.real,fiber_volume compact conv]

theorem centered_moment {a h : ℝ} (ha : 0≤a) (hh : a≤h) :
    (∫ s in Icc (-a) a,s^2) ≤ h^2/3 * volume.real (Icc (-a) a) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),integral_pow]
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤a+a)]
  nlinarith only [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hh) ha]

theorem directional_fiber {K : Set (Coords (n+1))} (compact : IsCompact K) (conv : Convex ℝ K)
    (i : Fin (n+1)) (sym : ∀ x∈K,update x i (-x i)∈K) {h : ℝ} (bound : ∀ x∈K, |x i|≤h) (y : Coords n) :
    (∫ s in fiber i K (insertCoord i 0 y), s^2)≤h^2/3*volume.real (fiber i K (insertCoord i 0 y)) := by
  let F:=fiber i K (insertCoord i 0 y)
  rcases F.eq_empty_or_nonempty with empty|ne
  · change (∫ s in F,s^2)≤h^2/3*volume.real F
    simp [empty]
  · have fI : F=Icc (sInf F) (sSup F) := eq_Icc_of_connected_compact ⟨ne,(fiber_convex conv _).isPreconnected⟩ (fiber_compact compact _)
    have finf : sInf F∈F := (fiber_compact compact _).sInf_mem ne
    have fsup : sSup F∈F := (fiber_compact compact _).sSup_mem ne
    have negClosed (s : ℝ) (hs : s∈F) : -s∈F := by
      have v:=sym (update (insertCoord i 0 y) i s) hs
      change update (insertCoord i 0 y) i (-s)∈K
      simpa only [update_self,update_idem] using v
    have a:=negClosed _ finf
    have b:=negClosed _ fsup
    have ha:=(Set.ext_iff.mp fI _).mp a
    have hb:=(Set.ext_iff.mp fI _).mp b
    have hi:=(Set.ext_iff.mp fI _).mp finf
    have ends : sInf F= -sSup F := by linarith [ha.2,hb.1]
    have pos : 0≤sSup F := by linarith [hi.2]
    have inK : update (insertCoord i 0 y) i (sSup F)∈K := (fiber_compact compact _).sSup_mem ne
    have hb:=bound _ inK
    simp only [update_self,abs_of_nonneg pos] at hb
    change (∫ s in F,s^2)≤h^2/3*volume.real F
    rw [fI,ends]
    exact centered_moment pos hb

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real
variable {n : ℕ}
def partialReflection (J : Finset (Fin (n+1))) (x : Coords (n+1)) : Coords (n+1) :=
  fun j=>if j∈J then x j else -x j

theorem steiner_diagonal {i : Fin (n+1)} {K : Set (Coords (n+1))} (c : Coords (n+1))
    (sym : ∀ x∈K,(fun j=>c j*x j)∈K) :
    ∀ x∈steiner i K,(fun j=>c j*x j)∈steiner i K := by
  rintro x ⟨a,ha,b,hb,hi⟩
  have eq (s : ℝ) : update (fun j=>c j*x j) i (c i*s)=(fun j=>c j*update x i s j) := by
    ext j;by_cases h:j=i <;> simp [h,update_of_ne]
  refine ⟨c i*a,?_,c i*b,?_,?_⟩
  · change update _ _ _∈K;rw [eq];exact sym _ ha
  · change update _ _ _∈K;rw [eq];exact sym _ hb
  · change c i*x i=_
    rw [hi];ring

theorem steiner_mirror {i : Fin (n+1)} {K : Set (Coords (n+1))} :
    ∀ x∈steiner i K,update x i (-x i)∈steiner i K := by
  rintro x ⟨a,ha,b,hb,hi⟩
  refine ⟨b,?_,a,?_,?_⟩
  · simpa only [fiber,Set.mem_setOf_eq,update_idem] using hb
  · simpa only [fiber,Set.mem_setOf_eq,update_idem] using ha
  · rw [update_self,hi];ring

theorem preserved_reflection {i : Fin (n+1)} {K : Set (Coords (n+1))} {J : Finset (Fin (n+1))}
    (sym : ∀ x∈K,partialReflection J x∈K) : ∀ x∈steiner i K,partialReflection J x∈steiner i K := by
  let c : Coords (n+1) := fun j=>if j∈J then 1 else -1
  have eq (x : Coords (n+1)) : (fun j=>c j*x j)=partialReflection J x := by
    ext j;by_cases h:j∈J <;> simp [partialReflection,c,h]
  simpa only [eq] using steiner_diagonal (i:=i) (K:=K) c (fun x hx=> (eq x).symm ▸ sym x hx)

theorem complete_axes {K : Set (Coords (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    (j : Fin (n+1)) {h : ℝ} (bound : ∀ x∈K, |x j|≤h) (J : Finset (Fin (n+1))) (hj : j∉J) :
    ∃ L : Set (Coords (n+1)), IsCompact L ∧ Convex ℝ L ∧ (∀ x∈L,partialReflection J x∈L) ∧
      (∀ x∈L, |x j|≤h) ∧ ∀ (f : ℝ→ℝ), Continuous f → (∫ x in L,f (x j))=∫ x in K,f (x j) := by
  classical
  induction J using Finset.induction with
  | empty =>
    refine ⟨K,ck,cv,?_,bound,fun _ _ => rfl⟩
    intro x hx
    rw [show partialReflection ∅ x= -x by ext k;simp [partialReflection]]
    exact sym _ hx
  | insert i J hi ih =>
    have ji : j≠i := fun e=>hj (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨L,hL,cL,sL,bL,gL⟩:=ih (fun hm=>hj (Finset.mem_insert_of_mem hm))
    refine ⟨steiner i L,steiner_compact hL,steiner_convex cL,?_,?_,?_⟩
    · intro x hx
      have hs:=preserved_reflection (i:=i) sL x hx
      have newSym:=steiner_mirror _ hs
      convert newSym using 1
      ext k;by_cases hki:k=i
      · subst k;simp [partialReflection,hi]
      · simp [partialReflection,Finset.mem_insert,update_of_ne hki,hki]
    · rintro x ⟨a,ha,b,hb,_⟩
      simpa [update_of_ne ji] using bL _ ha
    · intro f hf
      exact (steiner_integral_coord hL cL ji hf).trans (gL f hf)

theorem coordinate_moment {K : Set (Coords (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    (j : Fin (n+1)) {h : ℝ} (bound : ∀ x∈K, |x j|≤h) :
    (∫ x in K,(x j)^2)≤h^2/3 * volume.real K := by
  classical
  obtain ⟨L,hL,cL,sL,bL,gL⟩:=complete_axes ck cv sym j bound (Finset.univ.erase j) (by simp)
  have reflection (x) : partialReflection (Finset.univ.erase j) x=update x j (-x j) := by
    ext k;by_cases hkj : k=j <;> simp [partialReflection,hkj,update_of_ne]
  have mirror : ∀ x∈L,update x j (-x j)∈L := fun x hx=> (reflection x) ▸ sL x hx
  have volumeEq:=gL (fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at volumeEq
  rw [←gL (fun s=>s^2) (continuous_id.pow 2),←volumeEq]
  rw [slice_integral hL j (g:=fun x=>(x j)^2) ((continuous_apply j).pow 2)]
  simp only [insertCoord,Fin.insertNth_apply_same]
  let F:=fun y : Coords n=>fiber j L (insertCoord j 0 y)
  have measL:=hL.isClosed.measurableSet
  let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) j
  have hp:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>volume (α:=ℝ)) j).symm
  have hreal (y : Coords n) : volume.real (F y)=∫ s : ℝ,L.indicator (fun _=> (1:ℝ)) (E.symm (s,y)) := by
    rw [show volume.real (F y)=(∫ _ in F y,(1:ℝ)) by simp]
    · rw [←integral_indicator (fiber_compact hL _).isClosed.measurableSet]
      apply integral_congr_ae;filter_upwards with s
      change (F y).indicator _ s=L.indicator _ (insertCoord j s y)
      have mem : s∈F y ↔ insertCoord j s y∈L := by simp [F,fiber,insertCoord,Fin.update_insertNth]
      by_cases hx:s∈F y
      · simp [hx,mem.mp hx]
      · have hy : insertCoord j s y∉L := fun h=>hx (mem.mpr h)
        rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have sliceInt (g : Coords (n+1)→ℝ) (cont : Continuous g) :
      Integrable (fun y : Coords n=>∫ s : ℝ,L.indicator g (E.symm (s,y))) := by
    have hG : Integrable (L.indicator g) := (integrable_indicator_iff measL).mpr (cont.continuousOn.integrableOn_compact hL)
    exact ((hp.integrable_comp_emb E.symm.measurableEmbedding).mpr hG).integral_prod_right
  have volInt : Integrable (fun y=>volume.real (F y)) := by simp_rw [hreal];exact sliceInt _ continuous_const
  have mass:=slice_integral hL j (g:=fun _=> (1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at mass
  rw [mass,←integral_const_mul]
  change (∫ y : Coords n,∫ s in F y,s^2)≤∫ y : Coords n,h^2/3*volume.real (F y)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>integral_nonneg (fun _=>sq_nonneg _))) (volInt.const_mul _)
  exact Filter.Eventually.of_forall (directional_fiber hL cL j mirror bL)

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Function Real
open scoped RealInnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem directional_moment {n : ℕ} {K : Set (Space (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    {u : Space (n+1)} (unit : ‖u‖=1) {h : ℝ} (bound : ∀ x∈K, |⟪u,x⟫|≤h) :
    (∫ x in K,⟪u,x⟫^2)≤h^2/3 * volume.real K := by
  let j : Fin (n+1):=0
  let e : Space (n+1):=EuclideanSpace.single j (1:ℝ)
  let R:=(ℝ ∙ (u-e))ᗮ.reflection
  have act:R u=e := Submodule.reflection_sub (by simpa [e,unit] using unit)
  let T : Space (n+1) ≃L[ℝ] Coords (n+1) := R.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)
  have pres : MeasurePreserving T volume volume := (PiLp.volume_preserving_ofLp _).comp R.measurePreserving
  have apply_j (x : Space (n+1)) : (T x) j=⟪u,x⟫ := by
    rw [←R.inner_map_map,act]
    simp [T,e,EuclideanSpace.inner_single_left]
  have cp : IsCompact (T '' K) := ck.image T.continuous
  have co : Convex ℝ (T '' K) := cv.linear_image T.toLinearMap
  have sy : ∀ y∈T '' K,-y∈T '' K := by rintro _ ⟨x,hx,rfl⟩;exact ⟨-x,sym x hx,map_neg ..⟩
  have hb : ∀ y∈T '' K,|y j|≤h := by rintro _ ⟨x,hx,rfl⟩;rw [apply_j];exact bound _ hx
  have g:=coordinate_moment cp co sy j hb
  rw [pres.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y=>(y j)^2) K] at g
  have veq:=pres.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _=>(1:ℝ)) K
  simp only [setIntegral_const,smul_eq_mul,mul_one] at veq
  simpa only [apply_j,veq] using g

structure IsotropicDensity (d : ℕ) (f : Space d→ℝ) : Prop where
  nonneg : ∀ x,0≤f x
  measurable : Measurable f
  usc : UpperSemicontinuous f
  even : ∀ x,f (-x)=f x
  logConcave : ∀ x y, ∀ a b : ℝ, 0<a→0<b→a+b=1→(f x)^a*(f y)^b≤f (a • x+b • y)
  integrable : Integrable f
  mass : (∫ x,f x)=1
  integrableSecond : ∀ u : Space d,Integrable (fun x=>⟪u,x⟫^2 * f x)
  isotropic : ∀ u : Space d,(∫ x,⟪u,x⟫^2 * f x)=‖u‖^2

theorem IsotropicDensity.mode {d : ℕ} {f : Space d→ℝ} (hf : IsotropicDensity d f) (x : Space d) : f x≤f 0 := by
  have h:=hf.logConcave x (-x) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [hf.even,smul_neg,add_neg_cancel] at h
  rcases (hf.nonneg x).eq_or_lt with hx|hx
  · rw [←hx];exact hf.nonneg 0
  · rwa [←Real.rpow_add hx,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at h

theorem IsotropicDensity.mode_pos {d : ℕ} {f : Space d→ℝ} (hf : IsotropicDensity d f) : 0<f 0 := by
  by_contra! h
  have zero : f=(fun _=>0) := funext fun x=>(le_trans (hf.mode x) h).antisymm (hf.nonneg x)
  have mass:=hf.mass;rw [zero] at mass;simp at mass

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set Real MeasureTheory
abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi 0)
def gammaTerm (k : ℕ) (s : ℝ) := exp (-s)*s^k
def level (d : ℕ) := √(((d:ℝ)+1)*(d+(1+1:ℝ)))

theorem gamma_integrable (k : ℕ) : Integrable (gammaTerm k) positiveRay := by
  change Integrable (fun s : ℝ=>exp (-s)*s^k) positiveRay
  simpa [positiveRay,IntegrableOn] using Real.GammaIntegral_convergent (show (0:ℝ)<(k:ℝ)+1 by positivity)

theorem gamma_eval (k : ℕ) : (∫ s,gammaTerm k s ∂positiveRay)=(k.factorial:ℝ) := by
  simpa [gammaTerm,positiveRay,Real.Gamma_nat_eq_factorial] using (Real.Gamma_eq_integral (show (0:ℝ)<(k:ℝ)+1 by positivity)).symm

theorem volumeGamma_integrable (k : ℕ) {V : ℝ→ℝ} (meas : Measurable V) {C : ℝ}
    (bounded : ∀ s, 0<s→|V s|≤C) : Integrable (fun s=>gammaTerm k s*V s) positiveRay := by
  apply (gamma_integrable k).mul_bdd meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs using bounded _ hs

/-- The crossing at the gamma moment radius bounds moments of the layer variable without a
choice of normalizing constant. -/
theorem layer_moment (d k : ℕ) {a : ℝ} (ha : 0<a)
    (exactMoment : ((d+k).factorial:ℝ)=a^k*d.factorial)
    {V : ℝ→ℝ} (meas : Measurable V) {C : ℝ} (bounded : ∀ s,0<s→|V s|≤C)
    (ratio : AntitoneOn (fun s=>V s/s^d) (Ioi 0)) :
    (∫ s,gammaTerm k s*V s ∂positiveRay) ≤ a^k*(∫ s,gammaTerm 0 s*V s ∂positiveRay) := by
  let q:=V a/a^d
  have ap : 0<a^d := pow_pos ha _
  have cmp (s:ℝ) (hs:0<s) : gammaTerm k s*V s-a^k*(gammaTerm 0 s*V s) ≤
      q*gammaTerm (d+k) s-(q*a^k)*gammaTerm d s := by
    have sp : 0<s^d := pow_pos hs _
    have id : q*gammaTerm (d+k) s-(q*a^k)*gammaTerm d s=(exp (-s)*(s^k-a^k))*(q*s^d) := by
      unfold gammaTerm;rw [pow_add];ring
    rw [id,show gammaTerm k s*V s-a^k*(gammaTerm 0 s*V s)=(exp (-s)*(s^k-a^k))*V s by simp [gammaTerm];ring]
    rcases le_total s a with h|h
    · have t : q≤V s/s^d := ratio hs ha h
      apply mul_le_mul_of_nonpos_left ((le_div_iff₀ sp).mp t)
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (pow_le_pow_left₀ hs.le h _))
    · have t : V s/s^d≤q := ratio ha hs h
      apply mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp t)
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ ha.le h _))
  have l:=volumeGamma_integrable k meas bounded
  have m:=(volumeGamma_integrable 0 meas bounded).const_mul (a^k)
  have r:=(gamma_integrable (d+k)).const_mul q
  have t:=(gamma_integrable d).const_mul (q*a^k)
  have h:=integral_mono_ae (l.sub m) (r.sub t)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs using cmp _ hs)
  simp only [Pi.sub_apply] at h
  rw [integral_sub l m,integral_sub r t,integral_const_mul,integral_const_mul,integral_const_mul,
    gamma_eval,gamma_eval,exactMoment] at h
  linarith only [h]

theorem gamma_level (d : ℕ) : 0<level d ∧ (d:ℝ)+1≤level d ∧ (level d)^2=((d:ℝ)+1)*(d+2) := by
  have pos : 0<((d:ℝ)+1)*(d+2) := by positivity
  have sq:=Real.sq_sqrt pos.le
  have form : level d=√(((d:ℝ)+1)*(d+2)) := by norm_num [level]
  rw [←form] at sq
  have hp : 0<level d := form ▸ Real.sqrt_pos.mpr pos
  refine ⟨hp,?_,sq⟩
  nlinarith only [sq,show 0≤(d:ℝ) by positivity,hp,sq_nonneg ((d:ℝ)+1-level d)]

theorem layer_affine (d : ℕ) {V : ℝ→ℝ} (meas : Measurable V) {C : ℝ} (bounded : ∀ s,0<s→|V s|≤C)
    (nonneg : ∀ s,0≤V s) (ratio : AntitoneOn (fun s=>V s/s^d) (Ioi 0)) {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    (∫ s, (A+B*s)^2*(exp (-s)*V s) ∂positiveRay)≤(A+B*level d)^2*(∫ s, exp (-s)*V s ∂positiveRay) := by
  have f1 : ((d+1).factorial:ℝ)=((d:ℝ)+1)^1*d.factorial := by simp [Nat.factorial_succ]
  have f2 : ((d+2).factorial:ℝ)=(level d)^2*d.factorial := by rw [(gamma_level d).2.2];simp [Nat.factorial_succ];ring
  have h1:=layer_moment d 1 (show 0<(d:ℝ)+1 by positivity) f1 meas bounded ratio
  have h2:=layer_moment d 2 (gamma_level d).1 f2 meas bounded ratio
  let M:=∫ s,gammaTerm 0 s*V s ∂positiveRay
  have m0 : 0≤M := by apply integral_nonneg;intro s;simp [gammaTerm,nonneg _,(exp_pos _).le,mul_nonneg]
  have repr (s:ℝ) : (A+B*s)^2*(exp (-s)*V s)=A^2*(gammaTerm 0 s*V s)+(2*A*B)*(gammaTerm 1 s*V s)+B^2*(gammaTerm 2 s*V s) := by simp [gammaTerm];ring
  simp_rw [repr]
  have i0:=(volumeGamma_integrable 0 meas bounded).const_mul (A^2)
  have i1:=(volumeGamma_integrable 1 meas bounded).const_mul (2*A*B)
  have i2:=(volumeGamma_integrable 2 meas bounded).const_mul (B^2)
  have i01 : Integrable (fun s=>A^2*(gammaTerm 0 s*V s)+(2*A*B)*(gammaTerm 1 s*V s)) positiveRay := i0.add i1
  rw [integral_add i01 i2,integral_add i0 i1,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [show (∫ s,exp (-s)*V s ∂positiveRay)=M by simp [M,gammaTerm]]
  change _≤((d:ℝ)+1)^1*M at h1
  change _≤(level d)^2*M at h2
  rw [pow_one] at h1
  have h1':=h1.trans (mul_le_mul_of_nonneg_right (gamma_level d).2.1 m0)
  change A^2*M+_+_≤_
  linarith only [mul_le_mul_of_nonneg_left h1' (show 0≤2*A*B by positivity),mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace Pointwise
variable {d : ℕ} {f : Space d→ℝ}

def K (f : Space d→ℝ) (R s : ℝ) := closedBall 0 R ∩ f ⁻¹' Ici (f 0*exp (-s))
def layerVol (f : Space d→ℝ) (R s : ℝ) := volume.real (K f R s)
def width (f : Space d→ℝ) (R : ℝ) (u : Space d) (s : ℝ) := sSup ((fun x=>⟪u,x⟫) '' K f R s)

theorem level_compact (hf : IsotropicDensity d f) (R s : ℝ) : IsCompact (K f R s) :=
  (isCompact_closedBall ..).inter_right (hf.usc.isClosed_preimage _)

theorem center_level (hf : IsotropicDensity d f) {R s : ℝ} (hR : 0≤R) (hs : 0≤s) : 0∈K f R s := by
  refine ⟨by simpa using hR,?_⟩
  change f 0*exp (-s)≤f 0
  simpa using mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith : -s≤0)) (hf.nonneg 0)

theorem level_subset (hf : IsotropicDensity d f) (R : ℝ) {s t : ℝ} (hst : s≤t) : K f R s⊆K f R t := by
  intro x hx;exact ⟨hx.1,(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hst)) (hf.nonneg 0)).trans hx.2⟩

theorem level_combo (hf : IsotropicDensity d f) {R s t a b : ℝ} {x y : Space d}
    (hx : x∈K f R s) (hy : y∈K f R t) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a • x+b • y∈K f R (a*s+b*t) := by
  rcases ha.eq_or_lt with rfl|ha
  · have : b=1 := by linarith
    simpa [this] using hy
  rcases hb.eq_or_lt with rfl|hb
  · have : a=1 := by linarith
    simpa [this] using hx
  refine ⟨(convex_closedBall (0:Space d) R) hx.1 hy.1 ha.le hb.le hab,?_⟩
  change _≤f _
  have mix:=hf.logConcave x y a b ha hb hab
  apply le_trans _ mix
  have l:=Real.rpow_le_rpow (mul_nonneg (hf.nonneg 0) (exp_pos _).le) hx.2 ha.le
  have r:=Real.rpow_le_rpow (mul_nonneg (hf.nonneg 0) (exp_pos _).le) hy.2 hb.le
  have p:=mul_le_mul l r (Real.rpow_nonneg (mul_nonneg (hf.nonneg 0) (exp_pos _).le) _) (Real.rpow_nonneg (hf.nonneg x) _)
  rw [Real.mul_rpow (hf.nonneg 0) (exp_pos _).le,Real.mul_rpow (hf.nonneg 0) (exp_pos _).le,
    ←Real.exp_mul,←Real.exp_mul,mul_mul_mul_comm,←Real.rpow_add hf.mode_pos,hab,Real.rpow_one,←Real.exp_add] at p
  convert p using 2 <;> ring

theorem level_convex (hf : IsotropicDensity d f) (R s : ℝ) : Convex ℝ (K f R s) := by
  intro x hx y hy a b ha hb h
  convert level_combo hf hx hy ha hb h using 2
  rw [←add_mul,h,one_mul]

theorem level_symm (hf : IsotropicDensity d f) (R s : ℝ) (x : Space d) (hx : x∈K f R s) : -x∈K f R s := by
  refine ⟨by simpa [mem_closedBall,dist_zero_right] using hx.1,?_⟩
  change _≤f (-x);rw [hf.even];exact hx.2

theorem level_mono (hf : IsotropicDensity d f) (R : ℝ) : Monotone (layerVol f R) := fun s t h=>
  measureReal_mono (level_subset hf R h) (level_compact hf R t).measure_ne_top

theorem level_ratio (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) :
    AntitoneOn (fun s=>layerVol f R s/s^d) (Ioi 0) := by
  intro s hs t ht hst
  change 0<s at hs
  change 0<t at ht
  have non : 0≤s/t := div_nonneg hs.le ht.le
  have le : s/t≤1 := (div_le_one ht).mpr hst
  have sub : (s/t) • K f R t ⊆ K f R s := by
    rintro _ ⟨x,hx,rfl⟩
    have m:=level_combo hf hx (center_level hf hR (s:=0) le_rfl) non (sub_nonneg.mpr le) (show s/t+(1-s/t)=1 by ring)
    simpa only [smul_zero,add_zero,mul_zero,div_mul_cancel₀ _ ht.ne'] using m
  have m:=measureReal_mono (μ:=volume) sub (level_compact hf R s).measure_ne_top
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume non,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg non _)] at m
  simp only [finrank_euclideanSpace_fin,div_pow] at m
  change s^d/t^d*layerVol f R t≤layerVol f R s at m
  apply (div_le_div_iff₀ (pow_pos ht _) (pow_pos hs _)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos ht _)] at m
  linarith only [m]

theorem width_attained (hf : IsotropicDensity d f) {R s : ℝ} (hR : 0≤R) (hs : 0≤s) (u : Space d) :
    ∃ x∈K f R s,⟪u,x⟫=width f R u s := by
  have compact : IsCompact ((fun x : Space d=>⟪u,x⟫) '' K f R s) := (level_compact hf R s).image (continuous_const.inner continuous_id (𝕜:=ℝ))
  exact compact.sSup_mem (Set.Nonempty.image _ ⟨0,center_level hf hR hs⟩)

theorem width_upper (hf : IsotropicDensity d f) {R s : ℝ} {x u : Space d} (hx : x∈K f R s) :
    ⟪u,x⟫≤width f R u s := le_csSup ((level_compact hf R s).image (continuous_const.inner continuous_id (𝕜:=ℝ))).bddAbove ⟨x,hx,rfl⟩

theorem width_mono (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    MonotoneOn (width f R u) (Ici 0) := by
  intro s hs t ht h
  obtain ⟨x,hx,e⟩:=width_attained hf hR hs u
  rw [←e];exact width_upper hf (level_subset hf R h hx)

theorem width_concave (hf : IsotropicDensity d f) {R : ℝ} (hR : 0≤R) (u : Space d) :
    ConcaveOn ℝ (Ici 0) (width f R u) := by
  refine ⟨convex_Ici 0,?_⟩
  intro s hs t ht a b ha hb hab
  obtain ⟨x,hx,ex⟩:=width_attained hf hR hs u
  obtain ⟨y,hy,ey⟩:=width_attained hf hR ht u
  have m:= width_upper (u:=u) hf (level_combo hf hx hy ha hb hab)
  simpa [inner_add_right,real_inner_smul_right,ex,ey,smul_eq_mul] using m

theorem supporting_line {f : ℝ→ℝ} (conc : ConcaveOn ℝ (Ici 0) f) (mon : MonotoneOn f (Ici 0)) (init : 0≤f 0) {a : ℝ} (ha : 0<a) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ A+B*a=f a ∧ ∀ s,0≤s→f s≤A+B*s := by
  let T := (fun s=>(f s-f a)/(s-a)) '' Ioi a
  have upper {x : ℝ} (hx : 0≤x) (hxa : x<a) : (f a-f x)/(a-x)∈upperBounds T := by
    rintro _ ⟨z,hz,rfl⟩;exact conc.slope_anti_adjacent hx (show 0≤z by linarith [show a<z from hz]) hxa hz
  have bed : BddAbove T := ⟨_,upper le_rfl ha⟩
  have ne : T.Nonempty := (nonempty_Ioi).image _
  let B:=sSup T
  have B0 : 0≤B := by
    obtain ⟨z,hz⟩:=ne
    have q:=le_csSup bed hz
    rcases hz with ⟨s,hs,rfl⟩
    exact (div_nonneg (sub_nonneg.mpr (mon ha.le (ha.trans hs).le hs.le)) (sub_nonneg.mpr hs.le)).trans q
  have b0:=csSup_le ne (upper le_rfl ha)
  change B≤(f a-f 0)/(a-0) at b0
  rw [le_div_iff₀ (by linarith)] at b0
  refine ⟨f a-B*a,B,by linarith,B0,by ring,?_⟩
  intro s hs
  rcases lt_trichotomy s a with h|rfl|h
  · have ub:=csSup_le ne (upper hs h)
    change B≤(f a-f s)/(a-s) at ub
    rw [le_div_iff₀ (sub_pos.mpr h)] at ub
    linarith
  · linarith
  · have lb : (f s-f a)/(s-a)≤B := le_csSup bed ⟨s,h,rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at lb
    linarith

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace
variable {d : ℕ} {f : Space d→ℝ}

theorem cutoff_integral {m v : ℝ} (hm : 0<m) (hv : 0≤v) (hvm : v≤m) :
    (∫ s,{r : ℝ | m*exp (-r)≤v}.indicator (fun r=>exp (-r)) s ∂positiveRay)=v/m := by
  rcases hv.eq_or_lt with rfl|hv
  · have emp : {r : ℝ | m*exp (-r)≤0}=∅ := by ext r;simp [not_le.mpr (mul_pos hm (exp_pos _))]
    simp [emp]
  let c:= -log (v/m)
  have c0 : 0≤c := neg_nonneg.mpr (log_nonpos (div_pos hv hm).le ((div_le_one hm).mpr hvm))
  have eq : {r : ℝ | m*exp (-r)≤v}=Ici c := by
    ext r;change m*exp (-r)≤v ↔ -log (v/m)≤r
    rw [mul_comm,←le_div_iff₀ hm,←exp_log (div_pos hv hm),exp_le_exp,log_exp];constructor <;> intro p <;> linarith
  rw [eq,integral_indicator measurableSet_Ici]
  change (∫ s,exp (-s) ∂(volume.restrict (Ioi 0)).restrict (Ici c))=_
  rw [Measure.restrict_restrict measurableSet_Ici]
  have it : (∫ s in Ici c ∩ Ioi 0,exp (-s))=exp (-c) := by
    rcases c0.eq_or_lt with e|h
    · rw [←e,inter_eq_right.mpr Ioi_subset_Ici_self,integral_exp_neg_Ioi]
    · have inc : Ici c⊆Ioi (0:ℝ) := fun x hx=>h.trans_le hx
      rw [inter_eq_left.mpr inc,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  rw [it]
  simp [c,Real.exp_log (div_pos hv hm)]

/-- Layer cake after an exponential reparametrization of the level. The truncation by a closed
ball permits arbitrary continuous test functions, including unbounded directional squares. -/
theorem level_integral (hf : IsotropicDensity d f) (R : ℝ) {g : Space d→ℝ} (cg : Continuous g) :
    (∫ s, exp (-s)*(∫ x in K f R s,g x) ∂positiveRay)=
    (∫ x in closedBall 0 R, g x*f x)/f 0 := by
  let ν:=(volume : Measure (Space d)).restrict (closedBall 0 R)
  let μ:=positiveRay
  let S:={z : ℝ×Space d | f 0*exp (-z.1)≤f z.2}
  let H:=S.indicator (fun z=>exp (-z.1)*g z.2)
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) (hf.measurable.comp measurable_snd)
  have ie : Integrable (fun s : ℝ=>exp (-s)) μ := by
    have h:=gamma_integrable 0
    simpa only [gammaTerm,pow_zero,mul_one] using (show Integrable (fun s=>gammaTerm 0 s) μ from h)
  have ig : Integrable g ν := cg.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  have hi : Integrable H (μ.prod ν) := (ie.mul_prod ig).indicator ms
  have left (s : ℝ) : (∫ x,H (s,x) ∂ν)=exp (-s)*(∫ x in K f R s,g x) := by
    let B:={x : Space d | f 0*exp (-s)≤f x}
    have mb : MeasurableSet B := measurableSet_le measurable_const hf.measurable
    change (∫ x,H (s,x) ∂ν)=_
    have eq (x) : H (s,x)=B.indicator (fun y=>exp (-s)*g y) x := by
      by_cases h:f 0*exp (-s)≤f x <;> simp [H,S,B,Set.indicator,h]
    simp_rw [eq]
    rw [integral_indicator mb]
    change (∫ x,exp (-s)*g x ∂(volume.restrict (closedBall 0 R)).restrict B)=_
    rw [Measure.restrict_restrict mb,integral_const_mul]
    rw [show B ∩ closedBall 0 R=K f R s from Set.inter_comm ..] 
  have right (x : Space d) : (∫ s,H (s,x) ∂μ)=g x*f x/f 0 := by
    have eq (s : ℝ) : H (s,x)=({r : ℝ | f 0*exp (-r)≤f x}.indicator (fun r=>exp (-r)) s)*g x := by
      by_cases h:f 0*exp (-s)≤f x <;> simp [H,S,Set.indicator,h]
    simp_rw [eq]
    rw [integral_mul_const,cutoff_integral hf.mode_pos (hf.nonneg x) (hf.mode x)];ring
  have sw := (integral_prod H hi).symm.trans (integral_prod_symm H hi)
  simp_rw [left,right] at sw
  rw [integral_div] at sw
  exact sw

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Metric Filter Topology
open scoped RealInnerProductSpace
variable {n : ℕ} {f : Space (n+1)→ℝ}

theorem truncated_moment (hf : IsotropicDensity (n+1) f) {R : ℝ} (hR : 0≤R)
    {u : Space (n+1)} (unit : ‖u‖=1) :
    3*(∫ x in closedBall 0 R,⟪u,x⟫^2*f x) ≤ (width f R u (level (n+1)))^2 * (∫ x in closedBall 0 R,f x) := by
  let a:=level (n+1)
  let V:=layerVol f R
  have non (s) : 0≤V s := ENNReal.toReal_nonneg
  have meas : Measurable V := (level_mono hf R).measurable
  have bounded (s : ℝ) (_ : 0<s) : |V s|≤volume.real (closedBall (0:Space (n+1)) R) := by
    rw [abs_of_nonneg (non _)]
    apply measureReal_mono (fun x hx=>hx.1) (isCompact_closedBall ..).measure_ne_top
  have w0 : 0≤width f R u 0 := by simpa using (width_upper (u:=u) hf (center_level hf hR (s:=0) le_rfl))
  obtain ⟨A,B,hA,hB,touch,dominates⟩:=supporting_line (width_concave hf hR u) (width_mono hf hR u) w0 (gamma_level (n+1)).1
  have dir (s : ℝ) (hs : 0≤s) :
      (∫ x in K f R s,⟪u,x⟫^2)≤(A+B*s)^2/3*V s := by
    apply directional_moment (level_compact hf R s) (level_convex hf R s) (level_symm hf R s) unit
    intro x hx
    have hi:=(width_upper (u:=u) hf hx).trans (dominates s hs)
    have lo:=(width_upper (u:=u) hf (level_symm hf R s x hx)).trans (dominates s hs)
    rw [inner_neg_right] at lo
    exact abs_le.mpr ⟨by linarith,hi⟩
  have repr (s:ℝ) : (A+B*s)^2*(exp (-s)*V s)=A^2*(gammaTerm 0 s*V s)+(2*A*B)*(gammaTerm 1 s*V s)+B^2*(gammaTerm 2 s*V s) := by simp [gammaTerm];ring
  have ir : Integrable (fun s=>(A+B*s)^2*(exp (-s)*V s)) positiveRay := by
    simp_rw [repr]
    exact (((volumeGamma_integrable 0 meas bounded).const_mul _).add ((volumeGamma_integrable 1 meas bounded).const_mul _)).add ((volumeGamma_integrable 2 meas bounded).const_mul _)
  have cmp : (∫ s,3*(exp (-s)*(∫ x in K f R s,⟪u,x⟫^2)) ∂positiveRay)≤
      ∫ s,(A+B*s)^2*(exp (-s)*V s) ∂positiveRay := by
    apply integral_mono_of_nonneg (.of_forall fun s=>by have e:=integral_nonneg (μ:=volume.restrict (K f R s)) (fun x=>sq_nonneg ⟪u,x⟫);positivity) ir
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    linarith only [mul_le_mul_of_nonneg_left (dir s hs.le) (exp_pos (-s)).le]
  have upper:=cmp.trans (layer_affine (n+1) meas bounded non (level_ratio hf hR) hA hB)
  have e1:=level_integral hf R (g:=fun _=>(1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at e1
  have e2:=level_integral hf R (g:=fun x=>⟪u,x⟫^2) ((continuous_const.inner continuous_id (𝕜:=ℝ)).pow 2)
  rw [integral_const_mul,e2,touch] at upper
  change (∫ s,exp (-s)*V s ∂positiveRay)=_ at e1
  rw [e1] at upper
  field_simp [hf.mode_pos.ne'] at upper
  exact (div_le_div_iff_of_pos_right hf.mode_pos).mp upper

theorem full_moment (hf : IsotropicDensity (n+1) f) {u : Space (n+1)} (unit : ‖u‖=1) {b : ℝ}
    (bound : ∀ x, f 0*exp (-level (n+1))≤f x → ⟪u,x⟫≤b) : √3≤b := by
  have le (k : ℕ) : 3*(∫ x in closedBall 0 (k:ℝ),⟪u,x⟫^2*f x)≤b^2 := by
    have low:=truncated_moment hf (R:=(k:ℝ)) (by positivity) unit
    obtain ⟨x,hx,e⟩:=width_attained hf (R:=(k:ℝ)) (by positivity) (gamma_level (n+1)).1.le u
    have wle : width f k u (level (n+1))≤b := e ▸ bound x hx.2
    have wn : 0≤width f k u (level (n+1)) := by simpa using (width_upper (u:=u) hf (center_level hf (by positivity : 0≤(k:ℝ)) (gamma_level (n+1)).1.le))
    have massBound : (∫ x in closedBall 0 (k:ℝ),f x)≤1 := by rw [←hf.mass];exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
    apply low.trans
    simpa using mul_le_mul (sq_le_sq' (by linarith) wle) massBound (integral_nonneg hf.nonneg) (sq_nonneg b)
  let C:=fun k : ℕ=> closedBall (0:Space (n+1)) (k:ℝ)
  have union : ⋃ k,C k=univ := by
    ext x;constructor
    · intro _;trivial
    · intro _;obtain ⟨k,hk⟩:=exists_nat_ge ‖x‖;exact mem_iUnion.mpr ⟨k,by simpa [C,mem_closedBall,dist_zero_right] using hk⟩
  have limit:=tendsto_setIntegral_of_monotone (f:=fun x=>⟪u,x⟫^2*f x) (fun k : ℕ=>(isClosed_closedBall (x:=(0:Space (n+1))) (ε:=(k:ℝ))).measurableSet)
    (show Monotone C from fun i j h=>closedBall_subset_closedBall (Nat.cast_le.mpr h)) (hf.integrableSecond u).integrableOn
  rw [union,setIntegral_univ,hf.isotropic,unit,one_pow] at limit
  have endpt:=(le_of_tendsto (limit.const_mul 3) (.of_forall le))
  have bp := bound 0 (show f 0*exp (-level (n+1))≤f 0 from (center_level hf (R:=0) le_rfl (gamma_level (n+1)).1.le).2)
  simp only [inner_zero_right] at bp
  apply (Real.sqrt_le_iff).mpr
  exact ⟨bp,by linarith⟩

/-- The relative lower bound on the closed Euclidean ball, in every positive dimension. -/
theorem relative_bound (hf : IsotropicDensity (n+1) f) (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-level (n+1))*f 0≤f x := by
  let S:=f ⁻¹' Ici (f 0*exp (-level (n+1)))
  have cv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    let R:=max ‖y‖ ‖z‖
    have ky:y∈K f R (level (n+1)) := ⟨by simpa [R,mem_closedBall,dist_zero_right] using (le_max_left ‖y‖ ‖z‖),hy⟩
    have kz:z∈K f R (level (n+1)) := ⟨by simpa [R,mem_closedBall,dist_zero_right] using (le_max_right ‖y‖ ‖z‖),hz⟩
    exact (level_convex hf R _ ky kz ha hb hab).2
  have mem : x∈S := by
    by_contra outside
    obtain ⟨g,c,small,large⟩:=geometric_hahn_banach_closed_point cv (hf.usc.isClosed_preimage _) outside
    let v:=(InnerProductSpace.toDual ℝ (Space (n+1))).symm g
    have ev (y : Space (n+1)) : ⟪v,y⟫=g y := InnerProductSpace.toDual_symm_apply
    have zS : 0∈S := (center_level hf (R:=0) le_rfl (gamma_level (n+1)).1.le).2
    have cp:=small 0 zS
    rw [map_zero] at cp
    have vn : v≠0 := by intro vz;have z:=ev x;rw [vz,inner_zero_left] at z;linarith
    have vp:=norm_pos_iff.mpr vn
    let u:=‖v‖⁻¹ • v
    have un : ‖u‖=1 := by simp [u,norm_smul,abs_of_pos vp,vp.ne']
    have eval (y) : ⟪u,y⟫=‖v‖⁻¹*g y := by rw [real_inner_smul_left,ev]
    have ge:=full_moment (u:=u) hf un (b:=‖v‖⁻¹*c) (by intro y hy;rw [eval];exact mul_le_mul_of_nonneg_left (small y hy).le (inv_pos.mpr vp).le)
    have xlt : ‖v‖⁻¹*c<⟪u,x⟫ := by rw [eval];exact mul_lt_mul_of_pos_left large (inv_pos.mpr vp)
    have norm:=real_inner_le_norm u x
    rw [un,one_mul] at norm
    linarith
  simpa only [mul_comm (exp _) (f 0)] using (show f 0*exp (-level (n+1))≤f x from mem)

end IsotropicRadius
end

section
namespace IsotropicRadius
open Set MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {d : ℕ} {f : Space d→ℝ}

def coordSq (x : Space d) := ∑ i,(x i)^2
def gauss (x : Space d) := exp (-(coordSq x)/2)

theorem trace_moment (hf : IsotropicDensity d f) :
    Integrable (fun x=>coordSq x*f x) ∧ (∫ x,coordSq x*f x)=d := by
  have innerC (i : Fin d) (x : Space d) : ⟪EuclideanSpace.single i (1:ℝ),x⟫=x i := by simp [EuclideanSpace.inner_single_left]
  have integ (i : Fin d) : Integrable (fun x : Space d=>(x i)^2*f x) := by
    simpa only [innerC] using hf.integrableSecond (EuclideanSpace.single i (1:ℝ))
  have val (i : Fin d) : (∫ x : Space d,(x i)^2*f x)=1 := by
    simpa [innerC] using hf.isotropic (EuclideanSpace.single i (1:ℝ))
  simp only [coordSq,Finset.sum_mul]
  exact ⟨integrable_finsetSum _ (fun i _=>integ i),by rw [integral_finsetSum _ (fun i _=>integ i)];simp [val]⟩

theorem gaussian_volume (d : ℕ) : Integrable (gauss (d:=d)) ∧ (∫ x : Space d,gauss x)=(√(2*π))^d := by
  let g:=fun x : ℝ=>exp (-(1/2:ℝ)*x^2)
  let G:=fun x : Fin d→ℝ=>∏ i,g (x i)
  have same (x : Space d) : gauss x=G (WithLp.ofLp x) := by
    unfold gauss G g coordSq
    rw [←Real.exp_sum]
    congr 1;rw [←Finset.mul_sum];ring
  have p:=PiLp.volume_preserving_ofLp (Fin d)
  have emb:=((MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm).measurableEmbedding
  have ig : Integrable G := Integrable.fintype_prod (fun _=>integrable_exp_neg_mul_sq (by norm_num : 0<(1/2:ℝ)))
  constructor
  · change Integrable (fun x : Space d=>gauss x)
    simp_rw [same]
    exact (p.integrable_comp_emb emb).mpr ig
  · simp_rw [same]
    rw [p.integral_comp emb,integral_fintype_prod_volume_eq_pow]
    rw [Fintype.card_fin]
    change (∫ x : ℝ, exp (-(1/2:ℝ)*x^2))^d=_
    rw [integral_gaussian];congr 2;ring

/-- The optimal Gaussian entropy comparison follows from the exponential tangent inequality
and the trace of the covariance matrix. -/
theorem mode_lower (hf : IsotropicDensity d f) :
    exp (-(d:ℝ)/2)≤f 0*(√(2*π))^d := by
  let c:=exp (-(d:ℝ)/2)
  have cp : 0<c := exp_pos _
  have t:=trace_moment hf
  have g:=gaussian_volume d
  have point (x : Space d) : c*((1+(d:ℝ)/2)*f x-(1/2)*(coordSq x*f x))≤f 0*gauss x := by
    have e:=mul_le_mul_of_nonneg_left (add_one_le_exp (((d:ℝ)-coordSq x)/2)) (mul_nonneg cp.le (hf.nonneg x))
    have product : c*exp (((d:ℝ)-coordSq x)/2)=gauss x := by
      dsimp only [c,gauss];rw [←exp_add];congr 1;ring
    have upper:=mul_le_mul_of_nonneg_right (hf.mode x) (show 0≤gauss x from (exp_pos _).le)
    rw [←product] at upper
    rw [←product]
    nlinarith only [e,upper]
  have i1:=hf.integrable.const_mul (1+(d:ℝ)/2)
  have i2:=t.1.const_mul (1/2)
  have innerInt : Integrable (fun x=> (1+(d:ℝ)/2)*f x-(1/2)*(coordSq x*f x)) := i1.sub i2
  have cmp:=integral_mono (innerInt.const_mul c) (g.1.const_mul (f 0)) point
  rw [integral_const_mul,integral_sub i1 i2,integral_const_mul,integral_const_mul,integral_const_mul,hf.mass,t.2,g.2] at cmp
  change c≤_
  linarith only [cmp]

theorem level_dim {d : ℕ} (hd : 1≤d) : level d≤√6*d := by
  have h : 1≤(d:ℝ) := by exact_mod_cast hd
  have sq:= (gamma_level d).2.2
  have r:=sq_sqrt (by norm_num : (0:ℝ)≤6)
  have p : (level d)^2≤(√6*(d:ℝ))^2 := by
    rw [sq,mul_pow,r];nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤5*(d:ℝ)+2 by positivity)]
  exact (sq_le_sq₀ (gamma_level d).1.le (by positivity)).mp p

theorem absolute_bound {n : ℕ} {f : Space (n+1)→ℝ} (hf : IsotropicDensity (n+1) f)
    (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-√6)/√(2*π*exp 1)≤(f x)^(1/((n+1:ℕ):ℝ)) := by
  let d:=n+1
  let c:=exp (-√6)/√(2*π*exp 1)
  let q:=√(2*π)
  have dpos : 0<(d:ℝ) := by dsimp [d];positivity
  have qp : 0<q := by dsimp [q];positivity
  have c0 : 0≤c := by dsimp [c];positivity
  have cs : c=exp (-(√6+1/2))/q := by
    have es : √(exp 1)=exp (1/2) := by
      rw [←Real.sqrt_sq (show 0≤exp (1/2) from (exp_pos _).le)]
      congr 1;rw [sq,←exp_add];norm_num
    dsimp [c,q];rw [Real.sqrt_mul (by positivity : 0≤2*π),es]
    rw [show -(√6+1/2)= -√6-1/2 by ring,exp_sub];ring
  have pp : c^d=exp (-(√6+1/2)*d)/q^d := by rw [cs,div_pow,mul_comm (-(√6+1/2)) (d:ℝ),Real.exp_nat_mul]
  have comp : exp (-(√6+1/2)*d)≤exp (-level d)*exp (-(d:ℝ)/2) := by
    rw [←exp_add,exp_le_exp]
    linarith only [level_dim (d:=d) (by dsimp [d];omega)]
  have center:=mode_lower hf
  change exp (-(d:ℝ)/2)≤f 0*q^d at center
  have lb:=relative_bound hf x hx
  change exp (-level d)*f 0≤f x at lb
  have power : c^d≤f x := by
    rw [pp,div_le_iff₀ (pow_pos qp _)]
    exact comp.trans ((mul_le_mul_of_nonneg_left center (exp_pos _).le).trans (by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right lb (pow_nonneg qp.le _)))
  have le:=Real.rpow_le_rpow (pow_nonneg c0 _) power (show 0≤1/(d:ℝ) by positivity)
  rw [←Real.rpow_natCast,←Real.rpow_mul c0,mul_one_div_cancel dpos.ne',Real.rpow_one] at le
  exact le

end IsotropicRadius
end

section
namespace IsotropicRadius
open Real

/-- Both quantitative bounds in the main theorem hold at the closed endpoint. -/
theorem density_theorem {n : ℕ} {f : Space (n+1)→ℝ} (hf : IsotropicDensity (n+1) f)
    (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-level (n+1))*f 0≤f x ∧ exp (-√6)/√(2*π*exp 1)≤(f x)^(1/((n+1:ℕ):ℝ)) :=
  ⟨relative_bound hf x hx,absolute_bound hf x hx⟩

end IsotropicRadius
end

section
namespace RadiusSections
open Set MeasureTheory Filter Topology
variable {X Y : Type*}
def vertical (K : Set (X×Y)) (x : X) := {y : Y | (x,y)∈K}

theorem vertical_compact [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {K : Set (X×Y)} (ck : IsCompact K) (x : X) : IsCompact (vertical K x) := by
  have eq : vertical K x=Prod.snd '' (K ∩ (Prod.fst ⁻¹' ({x}:Set X))) := by
    ext y;constructor
    · intro h;exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨a,y⟩,⟨h,e⟩,rfl⟩
      change a=x at e;subst a;exact h
  rw [eq];exact (ck.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem vertical_convex [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    {K : Set (X×Y)} (cv : Convex ℝ K) (x : X) : Convex ℝ (vertical K x) := by
  intro p hp q hq a b ha hb hab
  have h:=cv (x:=(x,p)) hp (y:=(x,q)) hq ha hb hab
  change (a • x+b • x,a • p+b • q)∈K at h
  rw [←add_smul,hab,one_smul] at h;exact h

section Measure
variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MeasureSpace Y]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure Y)]

def sectionVolume (K : Set (X×Y)) (x : X) := volume.real (vertical K x)

theorem section_usc [Measure.OuterRegular (volume : Measure Y)] {K : Set (X×Y)} (ck : IsCompact K) :
    UpperSemicontinuous (sectionVolume K) := by
  intro x r hr
  have ne:=(vertical_compact ck x).measure_ne_top (μ:=volume)
  have rpos : 0<r := ENNReal.toReal_nonneg.trans_lt hr
  have small : volume (vertical K x)<ENNReal.ofReal r := (ENNReal.lt_ofReal_iff_toReal_lt ne).mpr hr
  obtain ⟨U,sub,op,mu⟩:=(vertical K x).exists_isOpen_lt_of_lt (μ:=volume) _ small
  let bad:=Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ)
  have closed: IsClosed bad := ((ck.inter_right (op.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have outside : x∉bad := by rintro ⟨⟨y,z⟩,⟨h,k⟩,rfl⟩;exact k (sub h)
  filter_upwards [closed.isOpen_compl.mem_nhds outside] with y hy
  have inc : vertical K y⊆U := by
    intro z hz
    by_contra h;exact hy ⟨(y,z),⟨hz,h⟩,rfl⟩
  apply (ENNReal.lt_ofReal_iff_toReal_lt (vertical_compact ck y).measure_ne_top).mp
  exact (measure_mono inc).trans_lt mu

end Measure

section Integral
variable [TopologicalSpace X] [T2Space X] [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [T2Space Y] [MeasureSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
  [IsFiniteMeasureOnCompacts (volume : Measure X)] [IsFiniteMeasureOnCompacts (volume : Measure Y)]

theorem projection_integral {K : Set (X×Y)} (ck : IsCompact K) {g : X→ℝ} (cg : Continuous g) :
    Integrable (fun x=>g x*sectionVolume K x) ∧ (∫ x,g x*sectionVolume K x)=∫ p in K,g p.1 := by
  have ms:=ck.isClosed.measurableSet
  let H:=K.indicator (fun p=>g p.1)
  have hi : Integrable H (volume.prod volume) := (integrable_indicator_iff ms).mpr ((cg.comp continuous_fst).continuousOn.integrableOn_compact ck)
  have eq (x) : (∫ y,H (x,y))=g x*sectionVolume K x := by
    have id (y) : H (x,y)=(vertical K x).indicator (fun _=>g x) y := by
      by_cases h:(x,y)∈K <;> simp [H,vertical,Set.indicator,h]
    simp_rw [id]
    rw [integral_indicator (vertical_compact ck x).isClosed.measurableSet,setIntegral_const,smul_eq_mul,mul_comm];rfl
  constructor
  · simpa only [eq] using hi.integral_prod_left
  · rw [←integral_indicator ms]
    change _=∫ p,H p ∂volume.prod volume
    rw [integral_prod H hi];simp_rw [eq]

theorem mass_projection {K : Set (X×Y)} (ck : IsCompact K) :
    Integrable (sectionVolume K) ∧ (∫ x,sectionVolume K x)=volume.real K := by
  simpa only [one_mul,setIntegral_const,smul_eq_mul,mul_one] using (projection_integral ck (g:=fun _=>(1:ℝ)) continuous_const)

end Integral
end RadiusSections
end

section
namespace RadiusSections
open Set MeasureTheory Real Filter Topology

theorem primitive_order {g : ℝ→ℝ} (continuous : Continuous g) {m : ℝ} (hm : 0<m) (low : ∀ x,m≤g x) (a : ℝ) :
    ∃ F : ℝ ≃o ℝ, (∀ x,F x=∫ t in a..x,g t) ∧ ∀ x,HasDerivAt F (g x) x := by
  let G:=fun x=>∫ t in a..x,g t
  have derivG (x) : HasDerivAt G (g x) x := intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable ..)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have strict:=strictMono_of_hasDerivAt_pos derivG (fun x=>hm.trans_le (low x))
  have diff (x y : ℝ) (h:x≤y) : m*(y-x)≤G y-G x := by
    have h' := intervalIntegral.integral_mono_on (μ:=volume) h (continuous_const.intervalIntegrable ..) (continuous.intervalIntegrable ..) (fun r _=>low r)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h'
    have add:=intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable (μ:=volume) a x) (continuous.intervalIntegrable (μ:=volume) x y)
    change _≤(∫ t in a..y,g t)-(∫ t in a..x,g t)
    linarith only [add,h']
  have sur : Function.Surjective G := by
    intro y
    let r:=|y|/m+1
    have pos : 0<r := by dsimp [r];positivity
    have scale : m*r=|y|+m := by dsimp [r];field_simp [hm.ne']
    have pole : G a=0 := by simp [G]
    have lo:=diff (a-r) a (by linarith)
    have hi:=diff a (a+r) (by linarith)
    have reach:=intermediate_value_Icc (f:=G) (show a-r≤a+r by linarith) (continuous_iff_continuousAt.mpr (fun x=>(derivG x).continuousAt)).continuousOn
    have h : y∈Icc (G (a-r)) (G (a+r)) := ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
    obtain ⟨x,_,hx⟩:=reach h;exact ⟨x,hx⟩
  exact ⟨strict.orderIsoOfSurjective G sur,fun _=>rfl,derivG⟩

theorem restricted_quantile {f : ℝ→ℝ} {a b : ℝ} (h : a<b) (hc : ContinuousOn f (Icc a b)) (positive : ∀ x∈Icc a b,0<f x) :
    let M:=∫ t in a..b,f t
    0<M ∧ ∃ F : ℝ→ℝ, StrictMono F ∧ ∀ s∈Ioo (0:ℝ) 1, F s∈Ioo a b ∧ HasDerivAt F (M/f (F s)) s := by
  let g:=fun x=>f (projIcc a b h.le x)
  have cg : Continuous g := hc.restrict.comp continuous_projIcc
  obtain ⟨x,hx,min⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le) hc
  obtain ⟨P,eq,der⟩:=primitive_order cg (positive x hx) (fun t=>min (projIcc a b h.le t).property) a
  have agrees {x} (hx:x∈Icc a b) : g x=f x := by simp [g,projIcc_of_mem _ hx]
  let M:=∫ t in a..b,f t
  have left:P a=0 := by simp [eq]
  have right:P b=M := by rw [eq];apply intervalIntegral.integral_congr;intro t ht;exact agrees (by simpa [uIcc_of_le h.le] using ht)
  have M0 : 0<M := by rw [←left,←right];exact P.strictMono h
  let F:=fun s : ℝ=>P.symm (s*M)
  have slope (s : ℝ) : P (F s)=s*M := P.apply_symm_apply _
  refine ⟨M0,F,fun s t h=>P.symm.strictMono (mul_lt_mul_of_pos_right h M0),?_⟩
  intro s hs
  have hab : F s∈Ioo a b := by
    constructor
    · apply P.lt_iff_lt.mp;rw [left,slope];exact mul_pos hs.1 M0
    · apply P.lt_iff_lt.mp;rw [right,slope];simpa using mul_lt_mul_of_pos_right hs.2 M0
  refine ⟨hab,?_⟩
  have d1:=der (F s)
  rw [agrees ⟨hab.1.le,hab.2.le⟩] at d1
  apply HasDerivAt.of_comp_left (f:=P) (h:=fun t:ℝ=>t*M) (P.symm.continuous.comp (continuous_id.mul continuous_const)).continuousAt d1
  · simpa using (hasDerivAt_id s).mul_const M
  · exact (positive _ ⟨hab.1.le,hab.2.le⟩).ne'
  · exact .of_forall slope

theorem prekopa_intervals {f g h : ℝ→ℝ} {a b c d u v : ℝ} (hab : a<b) (hcd : c<d)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d))
    (fp : ∀ x∈Icc a b,0<f x) (gp : ∀ x∈Icc c d,0<g x) (hi : Integrable h) (hn : ∀ x,0≤h x)
    (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (cross : ∀ x∈Ioo a b, ∀ y∈Ioo c d,(f x)^u*(g y)^v≤h (u*x+v*y)) :
    (∫ x in a..b,f x)^u*(∫ y in c..d,g y)^v≤∫ z,h z := by
  let M:=∫ x in a..b,f x
  let N:=∫ y in c..d,g y
  obtain ⟨mp,P,pmono,p⟩:=restricted_quantile hab cf fp
  obtain ⟨np,Q,qmono,q⟩:=restricted_quantile hcd cg gp
  let H:=fun s=>u*P s+v*Q s
  let D:=fun s=>u*(M/f (P s))+v*(N/g (Q s))
  have der (s : ℝ) (hs : s∈Ioo 0 1) : HasDerivWithinAt H (D s) (Ioo 0 1) s :=
    (((p s hs).2.const_mul u).add ((q s hs).2.const_mul v)).hasDerivWithinAt
  have mon : MonotoneOn H (Ioo 0 1) := fun s _ t _ st=>add_le_add (mul_le_mul_of_nonneg_left (pmono.monotone st) hu.le) (mul_le_mul_of_nonneg_left (qmono.monotone st) hv.le)
  have integrate:=integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h
  have integ:=(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h).mp hi.integrableOn
  have point (s : ℝ) (hs : s∈Ioo 0 1) : M^u*N^v≤D s*h (H s) := by
    have hp:=p s hs
    have hq:=q s hs
    have f0:=fp (P s) ⟨hp.1.1.le,hp.1.2.le⟩
    have g0:=gp (Q s) ⟨hq.1.1.le,hq.1.2.le⟩
    have am:=Real.geom_mean_le_arith_mean2_weighted hu.le hv.le (div_pos mp f0).le (div_pos np g0).le sum
    have comp:=cross _ hp.1 _ hq.1
    change _≤D s at am
    have inequality:=mul_le_mul am comp (mul_nonneg (Real.rpow_nonneg f0.le _) (Real.rpow_nonneg g0.le _)) ((by dsimp [D];positivity):0≤D s)
    rw [Real.div_rpow mp.le f0.le,Real.div_rpow np.le g0.le] at inequality
    convert inequality using 1 <;> try rfl
    dsimp only [M,N]
    field_simp [(Real.rpow_pos_of_pos f0 u).ne',(Real.rpow_pos_of_pos g0 v).ne']
  have comp:=setIntegral_mono_on (μ:=volume) (s:=Ioo 0 1) (f:=fun _=>(M^u*N^v)) (g:=fun x=>D x • h (H x))
    (integrableOn_const (by simp)) integ measurableSet_Ioo point
  simp only [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo] at comp
  simp only [smul_eq_mul] at integrate
  rw [←integrate] at comp
  apply le_trans _ (setIntegral_le_integral hi (.of_forall hn) (s:=H '' Ioo 0 1))
  simpa [smul_eq_mul] using comp

end RadiusSections
end

section
namespace RadiusSections
open Set MeasureTheory Real Filter Topology
def ConcaveDensity (f : ℝ→ℝ) := ∀ (x y a b : ℝ),0<a→0<b→a+b=1→(f x)^a*(f y)^b≤f (a*x+b*y)

theorem positivity_interval {f : ℝ→ℝ} (nn : ∀ x,0≤f x) (conc : ConcaveDensity f) (intg : Integrable f)
    (mpos : 0<∫ x,f x) (lower : BddBelow {x | 0<f x}) (upper : BddAbove {x | 0<f x}) :
    ∃ a b : ℝ, a<b ∧ (∀ x∈Ioo a b,0<f x) ∧ ContinuousOn f (Ioo a b) ∧ (∫ x in a..b,f x)=∫ x,f x := by
  let S:={x | 0<f x}
  have nS : S.Nonempty := by
    by_contra! he
    have zero : f=(fun _=>0) := funext fun x=>le_antisymm (le_of_not_gt (fun hx=> (Set.nonempty_iff_ne_empty.mp (show S.Nonempty from ⟨x,hx⟩)) he)) (nn _)
    rw [zero] at mpos;simp at mpos
  have cs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl|ha
    · have : b=1 := by linarith
      simpa [this] using hy
    rcases hb.eq_or_lt with rfl|hb
    · have : a=1 := by linarith
      simpa [this] using hx
    exact (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)).trans_le (conc x y a b ha hb hab)
  let a:=sInf S
  let b:=sSup S
  have inPos : Ioo a b⊆S := by
    intro x hx
    obtain ⟨l,hl,hlx⟩:=exists_lt_of_csInf_lt nS hx.1
    obtain ⟨r,hr,hxr⟩:=exists_lt_of_lt_csSup nS hx.2
    exact cs.ordConnected.out hl hr ⟨hlx.le,hxr.le⟩
  have inc : S⊆Icc a b := fun x hx=>⟨csInf_le lower hx,le_csSup upper hx⟩
  have mass : (∫ t in Icc a b, f t)=∫ t,f t := by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae;filter_upwards with x
    by_cases hx : x∈Icc a b
    · simp [hx]
    · have z : f x=0 := (le_of_not_gt (fun h=>hx (inc h))).antisymm (nn _)
      simp [hx,z]
  have ab : a<b := by
    by_contra! hb
    have eq : b=a := hb.antisymm (csInf_le_csSup nS lower upper)
    rw [eq,Icc_self] at mass;simp at mass;linarith
  have lc : ConcaveOn ℝ S (fun x=>log (f x)) := by
    refine ⟨cs,?_⟩
    intro x hx y hy u v hu hv huv
    rcases hu.eq_or_lt with rfl|hu
    · have : v=1 := by linarith
      simp [this]
    rcases hv.eq_or_lt with rfl|hv
    · have : u=1 := by linarith
      simp [this]
    have h:=log_le_log (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (conc x y u v hu hv huv)
    simpa only [log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',log_rpow hx,log_rpow hy,smul_eq_mul] using h
  have cc := continuous_exp.comp_continuousOn (lc.continuousOn_interior.mono (interior_maximal inPos isOpen_Ioo))
  refine ⟨a,b,ab,inPos,cc.congr (fun x hx=>(exp_log (inPos hx)).symm),?_⟩
  rw [intervalIntegral.integral_of_le ab.le,←integral_Icc_eq_integral_Ioc,mass]

theorem prekopa {f g h : ℝ→ℝ} (nf : ∀ x,0≤f x) (ng : ∀ x,0≤g x) (nh : ∀ x,0≤h x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h) (cf : ConcaveDensity f) (cg : ConcaveDensity g)
    (fl : BddBelow {x | 0<f x}) (fu : BddAbove {x | 0<f x}) (gl : BddBelow {x | 0<g x}) (gu : BddAbove {x | 0<g x})
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (cross : ∀ x y, (f x)^u*(g y)^v≤h (u*x+v*y)) :
    (∫ x,f x)^u*(∫ y,g y)^v≤∫ z,h z := by
  have nf0 : 0≤∫ x,f x := integral_nonneg nf
  have ng0 : 0≤∫ x,g x := integral_nonneg ng
  rcases nf0.eq_or_lt with z|fp
  · rw [←z,zero_rpow hu.ne',zero_mul];exact integral_nonneg nh
  rcases ng0.eq_or_lt with z|gp
  · rw [←z,zero_rpow hv.ne',mul_zero];exact integral_nonneg nh
  obtain ⟨a,b,ab,pf,fc,fmass⟩:=positivity_interval nf cf if' fp fl fu
  obtain ⟨c,d,cd,pg,gc,gmass⟩:=positivity_interval ng cg ig gp gl gu
  let left:=fun (l r e : ℝ)=>l+e*(r-l)/3
  let right:=fun (l r e : ℝ)=>r-e*(r-l)/3
  have sub {l r e : ℝ} (lr:l<r) (he:e∈Ioo 0 1) :
      left l r e<right l r e ∧ Icc (left l r e) (right l r e)⊆Ioo l r := by
    have p:=mul_pos he.1 (sub_pos.mpr lr)
    have q:=mul_lt_mul_of_pos_right he.2 (sub_pos.mpr lr)
    dsimp [left,right];constructor
    · linarith
    · rintro x ⟨h1,h2⟩;exact ⟨by linarith,by linarith⟩
  have bound {e : ℝ} (he:e∈Ioo 0 1) :
      (∫ x in left a b e..right a b e,f x)^u * (∫ x in left c d e..right c d e,g x)^v≤∫ z,h z := by
    have s:=sub ab he
    have t:=sub cd he
    exact prekopa_intervals s.1 t.1 (fc.mono s.2) (gc.mono t.2) (fun x hx=>pf x (s.2 hx)) (fun x hx=>pg x (t.2 hx))
      ih nh hu hv sum (fun x _ y _=>cross x y)
  have continuousInt {g : ℝ→ℝ} (gi : Integrable g) (l r : ℝ) :
      Continuous (fun e=>∫ x in left l r e..right l r e,g x) := by
    let G:=fun y=>∫ x in (0:ℝ)..y,g x
    have cG : Continuous G := intervalIntegral.continuous_primitive (fun a b=>gi.intervalIntegrable) 0
    have eq (e : ℝ) : (∫ x in left l r e..right l r e,g x)=G (right l r e)-G (left l r e) := by
      have h:=intervalIntegral.integral_add_adjacent_intervals (gi.intervalIntegrable (a:=0) (b:=left l r e)) (gi.intervalIntegrable (b:=right l r e))
      dsimp [G];linarith only [h]
    simp_rw [eq];apply Continuous.sub <;> apply cG.comp <;> dsimp [left,right] <;> fun_prop
  have cont := ((continuousInt if' a b).rpow_const fun _=>Or.inr hu.le).mul ((continuousInt ig c d).rpow_const fun _=>Or.inr hv.le)
  have close : (0:ℝ)∈closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];simp
  have h:=(closure_minimal (t:={e : ℝ | (∫ x in left a b e..right a b e,f x)^u*(∫ x in left c d e..right c d e,g x)^v≤∫ z,h z}) (fun e he=>bound he) (isClosed_le cont continuous_const)) close
  change (∫ x in left a b 0..right a b 0,f x)^u*(∫ x in left c d 0..right c d 0,g x)^v≤_ at h
  simpa [left,right,fmass,gmass] using h

end RadiusSections
end

section
namespace RadiusSections
open Set MeasureTheory Real
abbrev Plane (k : ℕ) := Fin k→ℝ

def Combine {E : Type*} [Add E] [SMul ℝ E] (u v : ℝ) (A B C : Set E) :=
  ∀ x∈A, ∀ y∈B,u • x+v • y∈C

def VolInequality (k : ℕ) := ∀ (A B C : Set (Plane k)),IsCompact A→IsCompact B→IsCompact C→
  Convex ℝ A→Convex ℝ B→Convex ℝ C→∀ u v : ℝ, 0<u→0<v→u+v=1→Combine u v A B C→
  (volume.real A)^u*(volume.real B)^v≤volume.real C

theorem profile_bounds {k : ℕ} {K : Set (ℝ×Plane k)} (ck : IsCompact K) :
    BddBelow {s | 0<sectionVolume K s} ∧ BddAbove {s | 0<sectionVolume K s} := by
  have sub : {s | 0<sectionVolume K s}⊆Prod.fst '' K := by
    intro s hs
    have ne : (vertical K s).Nonempty := by
      by_contra! emp;change 0<volume.real (vertical K s) at hs;simp [emp] at hs
    obtain ⟨z,hz⟩:=ne
    exact ⟨(s,z),hz,rfl⟩
  exact ⟨(ck.image continuous_fst).bddBelow.mono sub,(ck.image continuous_fst).bddAbove.mono sub⟩

theorem product_bm {k : ℕ} (ind : VolInequality k) {A B C : Set (ℝ×Plane k)}
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  have cross {A B C : Set (ℝ×Plane k)} (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C)
      (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
      {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) (s t : ℝ) :
      (sectionVolume A s)^u*(sectionVolume B t)^v≤sectionVolume C (u*s+v*t) := by
    apply ind _ _ _ (vertical_compact ca _) (vertical_compact cb _) (vertical_compact cc _)
      (vertical_convex va _) (vertical_convex vb _) (vertical_convex vc _) _ _ hu hv sum
    intro x hx y hy
    exact mix (s,x) hx (t,y) hy
  have logc {K : Set (ℝ×Plane k)} (ck : IsCompact K) (cv : Convex ℝ K) : ConcaveDensity (sectionVolume K) := by
    intro s t u v hu hv hab
    apply cross ck ck ck cv cv cv hu hv hab _ s t
    exact fun _ hx _ hy=>cv hx hy hu.le hv.le hab
  obtain ⟨af,am⟩:=mass_projection ca
  obtain ⟨bf,bm⟩:=mass_projection cb
  obtain ⟨cf,cm⟩:=mass_projection cc
  rw [←am,←bm,←cm]
  exact prekopa (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
    af bf cf (logc ca va) (logc cb vb) (profile_bounds ca).1 (profile_bounds ca).2
    (profile_bounds cb).1 (profile_bounds cb).2 hu hv sum (cross ca cb cc va vb vc hu hv sum mix)

theorem brunn (k : ℕ) : VolInequality k := by
  induction k with
  | zero =>
    intro A B C ca cb cc va vb vc u v hu hv sum mix
    rcases A.eq_empty_or_nonempty with rfl|na
    · simp [Real.zero_rpow hu.ne',Measure.real]
    rcases B.eq_empty_or_nonempty with rfl|nb
    · simp [Real.zero_rpow hv.ne',Measure.real]
    have nc : C.Nonempty := ⟨_,mix _ na.choose_spec _ nb.choose_spec⟩
    have all (D : Set (Plane 0)) (ne : D.Nonempty) : D=univ := Subsingleton.eq_univ_of_nonempty ne
    rw [all A na,all B nb,all C nc]
    simp [Measure.real,Measure.volume_pi_eq_dirac (0:Plane 0)]
  | succ n ind =>
    intro A B C ca cb cc va vb vc u v hu hv sum mix
    let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have p:=volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have cont : Continuous E := (continuous_apply 0).prodMk (continuous_pi fun i=>continuous_apply ((0:Fin (n+1)).succAbove i))
    have combo (x y : Plane (n+1)) (a b : ℝ) : E (a • x+b • y)=a • E x+b • E y := rfl
    have convexImage {D : Set (Plane (n+1))} (hc : Convex ℝ D) : Convex ℝ (E '' D) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      exact ⟨_,hc hx hy ha hb hab,combo ..⟩
    have volImage (D : Set (Plane (n+1))) : volume.real (E '' D)=volume.real D := by
      have eq:=p.setIntegral_image_emb E.measurableEmbedding (fun _=>(1:ℝ)) D
      simpa [E] using eq
    rw [←volImage A,←volImage B,←volImage C]
    apply product_bm ind (ca.image cont) (cb.image cont) (cc.image cont) (convexImage va) (convexImage vb) (convexImage vc) hu hv sum
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,mix _ hx _ hy,combo ..⟩

end RadiusSections
end

section
namespace RadiusSections
open IsotropicRadius MeasureTheory Real Set
open scoped RealInnerProductSpace Pointwise

theorem euclidean_bm {k : ℕ} {A B C : Set (Space k)} (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C) {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (combine : Combine u v A B C) : (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k=>ℝ)
  have hp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have eq (S : Set (Space k)) : volume.real (e '' S)=volume.real S := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hp.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _=>(1:ℝ)) S
  rw [←eq A,←eq B,←eq C]
  apply brunn k _ _ _ (ca.image e.continuous) (cb.image e.continuous) (cc.image e.continuous)
    (va.linear_image e.toLinearMap) (vb.linear_image e.toLinearMap) (vc.linear_image e.toLinearMap) u v hu hv sum
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,combine _ hx _ hy,by simp⟩

section BodyData

theorem finite_space {k : ℕ} : FiniteDimensional ℝ (Space k) := inferInstance
theorem borel_space {k : ℕ} : BorelSpace (Space k) := inferInstance
attribute [local instance 2000] finite_space borel_space

def normalizedSection {d k : ℕ} (K : Set (Space d×Space k)) (L : ℝ) (x : Space d) :=
  L^d*sectionVolume K (L • x)

def BodyIsotropy {d k : ℕ} (K : Set (Space d×Space k)) (L : ℝ) :=
  ∀ (u : Space d) (v : Space k), (∫ p in K,((∑ i,p.1 i*u i)+(∑ i,p.2 i*v i))^2)=L^2*(‖u‖^2+‖v‖^2)

end BodyData

theorem section_density {d k : ℕ} {K : Set (Space d×Space k)} (ck : IsCompact K) (cv : Convex ℝ K)
    (sym : ∀ p∈K,-p∈K) (vol : volume.real K=1) {L : ℝ} (hL : 0<L) (isot : BodyIsotropy K L) :
    IsotropicDensity d (normalizedSection K L) := by
  let g:=sectionVolume K
  have cn := section_usc ck
  obtain ⟨intg,mass⟩:=mass_projection ck
  have pos : 0<L^d := pow_pos hL _
  have Dusc : UpperSemicontinuous (normalizedSection K L) := by
    have cs : UpperSemicontinuous (fun x : Space d=>g (L • x)) := cn.comp (show Continuous (fun x : Space d=>L • x) by fun_prop)
    intro x b hb
    change L^d*g (L • x)<b at hb
    have neigh:=cs x (b/(L^d)) ((lt_div_iff₀ pos).mpr (by simpa [mul_comm] using hb))
    filter_upwards [neigh] with y hy
    change L^d*g (L • y)<b
    simpa [mul_comm] using (lt_div_iff₀ pos).mp hy
  have moments (u : Space d) : Integrable (fun x=>⟪u,x⟫^2*g x) ∧ (∫ x,⟪u,x⟫^2*g x)=L^2*‖u‖^2 := by
    have pr:=projection_integral ck (g:=fun x=>⟪u,x⟫^2) ((continuous_const.inner continuous_id (𝕜:=ℝ)).pow 2)
    exact ⟨pr.1,pr.2.trans (by simpa [PiLp.inner_apply,real_inner_comm] using isot u 0)⟩
  have scale (u x : Space d) : ⟪u,x⟫^2*normalizedSection K L x=(L^d/L^2)*(⟪u,L • x⟫^2*g (L • x)) := by
    simp only [normalizedSection,g,real_inner_smul_right];field_simp [hL.ne']
  refine ⟨fun x=>mul_nonneg pos.le ENNReal.toReal_nonneg,Dusc.measurable,Dusc,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have negS (y : Space d) : vertical K (-y)= -vertical K y := by
      ext z;change (-y,z)∈K ↔ (y,-z)∈K
      constructor <;> intro p <;> simpa using sym _ p
    simp [normalizedSection,sectionVolume,smul_neg,negS,Measure.real]
  · intro x y u v hu hv hab
    have c:=euclidean_bm (vertical_compact ck (L • x)) (vertical_compact ck (L • y)) (vertical_compact ck (L • (u • x+v • y)))
      (vertical_convex cv _) (vertical_convex cv _) (vertical_convex cv _) hu hv hab (by
        intro p hp q hq
        have m:=cv (x:=(L • x,p)) hp (y:=(L • y,q)) hq hu.le hv.le hab
        change (u • (L • x)+v • (L • y),u • p+v • q)∈K at m
        change (L • (u • x+v • y),u • p+v • q)∈K
        simpa only [smul_add,smul_comm L u,smul_comm L v] using m)
    unfold normalizedSection
    rw [Real.mul_rpow pos.le (show 0≤sectionVolume K (L • x) from ENNReal.toReal_nonneg),Real.mul_rpow pos.le (show 0≤sectionVolume K (L • y) from ENNReal.toReal_nonneg),mul_mul_mul_comm,←Real.rpow_add pos,hab,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left c pos.le
  · exact (intg.comp_smul hL.ne').const_mul _
  · unfold normalizedSection
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ L (hR:=hL.le),finrank_euclideanSpace_fin,
      smul_eq_mul,mass,vol,mul_one,mul_inv_cancel₀ pos.ne']
  · intro u;simp_rw [scale];exact ((moments u).1.comp_smul hL.ne').const_mul _
  · intro u;simp_rw [scale]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (fun y=>⟪u,y⟫^2*g y) L (hR:=hL.le),
      finrank_euclideanSpace_fin,smul_eq_mul,(moments u).2]
    field_simp [hL.ne']

/-- The noncentral section estimate in orthogonal coordinates. The first factor is the plane
of translations, and each fiber carries Lebesgue measure on its actual complementary plane. -/
theorem section_lower {n k : ℕ} {K : Set (Space (n+1)×Space k)} (ck : IsCompact K) (cv : Convex ℝ K)
    (sym : ∀ p∈K,-p∈K) (vol : volume.real K=1) {L : ℝ} (hL : 0<L) (isot : BodyIsotropy K L)
    (y : Space (n+1)) (hy : ‖y‖≤√3*L) :
    exp (-√6)/(L*√(2*π*exp 1)) ≤ (volume.real {z : Space k | (y,z)∈K})^(1/((n+1:ℕ):ℝ)) := by
  let x:=L⁻¹ • y
  have norm : ‖x‖≤√3 := by
    rw [show ‖x‖=‖y‖/L by simp [x,norm_smul,abs_of_pos hL,div_eq_mul_inv,mul_comm]]
    exact (div_le_iff₀ hL).mpr hy
  have lb:=absolute_bound (section_density ck cv sym vol hL isot) x norm
  have eq : L • x=y := by simp [x,smul_smul,hL.ne']
  rw [normalizedSection,eq,Real.mul_rpow (pow_nonneg hL.le _) (show 0≤sectionVolume K y from ENNReal.toReal_nonneg),
    ←Real.rpow_natCast,←Real.rpow_mul hL.le,mul_one_div_cancel (show ((n+1:ℕ):ℝ)≠0 by positivity),Real.rpow_one] at lb
  change _≤(sectionVolume K y)^_
  rw [show exp (-√6)/(L*√(2*π*exp 1))=(exp (-√6)/√(2*π*exp 1))/L by ring]
  apply (div_le_iff₀ hL).mpr;simpa [mul_comm] using lb

end RadiusSections
end

section
namespace InformationLevels
open Set Filter MeasureTheory Real Metric RadiusSections IsotropicRadius
open scoped Topology Pointwise ENNReal

/-- Truncating a convex set by concentric balls gives compact convex approximations
after taking closure. The boundary of the original set is Lebesgue-null. -/
def trunc {k : ℕ} (A : Set (Space k)) (n : ℕ) := closure A ∩ closedBall 0 n

theorem trunc_volume {k : ℕ} {A : Set (Space k)} (cv : Convex ℝ A) (fin : volume A ≠ ∞) :
    Tendsto (fun n => volume.real (trunc A n)) atTop (𝓝 (volume.real A)) := by
  have eq : (⋃ n, trunc A n)=closure A := by
    ext x;constructor
    · rintro ⟨_,⟨n,rfl⟩,h⟩;exact h.1
    · intro h
      obtain ⟨n,hn⟩:=exists_nat_ge (dist x 0)
      exact mem_iUnion.mpr ⟨n,h,hn⟩
  have mono : Monotone (trunc A) := by
    intro a b hab x hx
    exact ⟨hx.1,closedBall_subset_closedBall (Nat.cast_le.mpr hab) hx.2⟩
  have lim:=tendsto_measure_iUnion_atTop (μ:=volume) mono
  rw [eq,measure_closure_of_null_frontier (cv.addHaar_frontier volume)] at lim
  exact (ENNReal.tendsto_toReal fin).comp lim

/-- The multiplicative Brunn–Minkowski inequality for arbitrary finite-volume convex sets. -/
theorem finite_bm {k : ℕ} {A B C : Set (Space k)} (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (fa : volume A≠∞) (fb : volume B≠∞) (fc : volume C≠∞) {u v : ℝ}
    (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  let f (z : Space k×Space k) := u • z.1+v • z.2
  have cf : Continuous f := (continuous_fst.const_smul u).add (continuous_snd.const_smul v)
  have m : MapsTo f (closure A ×ˢ closure B) (closure C) := by
    rw [←closure_prod_eq]
    exact (show MapsTo f (A ×ˢ B) C from fun z hz=>mix _ hz.1 _ hz.2).closure cf
  have compact (S : Set (Space k)) (n : ℕ) : IsCompact (trunc S n) :=
    (isCompact_closedBall _ _).inter_left isClosed_closure
  have convex {S : Set (Space k)} (h : Convex ℝ S) (n : ℕ) : Convex ℝ (trunc S n) :=
    h.closure.inter (convex_closedBall _ _)
  apply le_of_tendsto_of_tendsto (( (trunc_volume va fa).rpow_const (.inr hu.le)).mul
    ((trunc_volume vb fb).rpow_const (.inr hv.le))) (trunc_volume vc fc)
  filter_upwards with n
  apply euclidean_bm (compact A n) (compact B n) (compact C n) (convex va n) (convex vb n) (convex vc n) hu hv sum
  intro x hx y hy
  exact ⟨m (show (x,y)∈closure A ×ˢ closure B from ⟨hx.1,hy.1⟩),
    convex_closedBall (0 : Space k) n hx.2 hy.2 hu.le hv.le sum⟩
theorem scaled_volume {k : ℕ} (A : Set (Space k)) {c : ℝ} (hc : 0<c) :
    volume.real (c • A)=c^k*volume.real A := by
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume hc.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _),finrank_euclideanSpace_fin];rfl

theorem scaled_finite {k : ℕ} {A : Set (Space k)} {c : ℝ} (hc : 0<c) (ha : volume A≠∞) :
    volume (c • A) ≠ ∞ := by
  rw [Measure.addHaar_smul_of_nonneg volume hc.le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha

/-- The arithmetic, dimension-dependent Brunn–Minkowski inequality obtained by
normalizing the two summands to unit volume. -/
theorem volume_root_bm {k : ℕ} (hk : k≠0) {A B C : Set (Space k)}
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C) (fa : volume A≠∞) (fb : volume B≠∞)
    (fc : volume C≠∞) (pa : 0<volume.real A) (pb : 0<volume.real B)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    u*(volume.real A)^((k:ℝ)⁻¹)+v*(volume.real B)^((k:ℝ)⁻¹) ≤ (volume.real C)^((k:ℝ)⁻¹) := by
  let a := (volume.real A)^((k:ℝ)⁻¹)
  let b := (volume.real B)^((k:ℝ)⁻¹)
  let r := u*a+v*b
  have ha : 0<a := Real.rpow_pos_of_pos pa _
  have hb : 0<b := Real.rpow_pos_of_pos pb _
  have hr : 0<r := add_pos (mul_pos hu ha) (mul_pos hv hb)
  have ha' : a^k=volume.real A := Real.rpow_inv_natCast_pow pa.le hk
  have hb' : b^k=volume.real B := Real.rpow_inv_natCast_pow pb.le hk
  have hs : u*a/r+v*b/r=1 := by rw [←add_div,div_self hr.ne']
  have hmix : Combine (u*a/r) (v*b/r) (a⁻¹ • A) (b⁻¹ • B) (r⁻¹ • C) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    refine ⟨_,mix x hx y hy,?_⟩
    simp only [smul_add,smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  have ineq := finite_bm (va.smul a⁻¹) (vb.smul b⁻¹) (vc.smul r⁻¹)
    (scaled_finite (inv_pos.mpr ha) fa) (scaled_finite (inv_pos.mpr hb) fb) (scaled_finite (inv_pos.mpr hr) fc)
    (div_pos (mul_pos hu ha) hr) (div_pos (mul_pos hv hb) hr) hs hmix
  rw [scaled_volume A (inv_pos.mpr ha),scaled_volume B (inv_pos.mpr hb),scaled_volume C (inv_pos.mpr hr),
    inv_pow,inv_pow,inv_pow,ha',hb',inv_mul_cancel₀ pa.ne',inv_mul_cancel₀ pb.ne',Real.one_rpow,Real.one_rpow,one_mul] at ineq
  have root : r^k≤volume.real C := by
    rwa [←div_eq_inv_mul,le_div_iff₀ (pow_pos hr k),one_mul] at ineq
  calc r = (r^k)^((k:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hr.le hk).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hr.le _) root (by positivity)

end InformationLevels
end

section
namespace InformationFluctuations
open MeasureTheory Real Set Filter
open scoped ENNReal Pointwise Topology
variable {n : ℕ} (s : InformationSource n)

theorem mem_level {p : Space n→ℝ} {t : ℝ} {x : Space n} :
    x∈levelAbove p t ↔ 0<p x ∧ information p x<t := by
  change exp (-t)<p x ↔ _
  constructor
  · intro h
    have hp:0<p x := (exp_pos _).trans h
    exact ⟨hp,by unfold information; linarith [((lt_log_iff_exp_lt hp).mpr h)]⟩
  · rintro ⟨hp,h⟩
    apply (lt_log_iff_exp_lt hp).mp
    unfold information at h;linarith

namespace InformationSource

theorem levels_combine (a b : ℝ) {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (sum : u+v=1) :
    RadiusSections.Combine u v (levelAbove s.density a) (levelAbove s.density b) (levelAbove s.density (u*a+v*b)) := by
  intro x hx y hy
  obtain ⟨px,ix⟩:=mem_level.mp hx
  obtain ⟨py,iy⟩:=mem_level.mp hy
  refine mem_level.mpr ⟨s.logConcave.1 px py hu hv sum,?_⟩
  have le:=s.logConcave.2 px py hu hv sum
  simp only [smul_eq_mul] at le
  rcases hu.eq_or_lt with h|h
  · subst u;simp_all
  · exact le.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ix h) (mul_le_mul_of_nonneg_left iy.le hv))

theorem level_convex (a : ℝ) : Convex ℝ (levelAbove s.density a) := by
  intro x hx y hy u v hu hv sum
  have h:=s.levels_combine a a hu hv sum x hx y hy
  rwa [←add_mul,sum,one_mul] at h

theorem level_finite (a : ℝ) : volume (levelAbove s.density a) ≠ ∞ := by
  let f (x : Space n) := ENNReal.ofReal (s.density x)
  let c := ENNReal.ofReal (exp (-a))
  have mc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have m := mul_meas_ge_le_lintegral (μ:=volume) (f:=f) s.measurable.ennreal_ofReal c
  have mass : (∫⁻ x,f x)=1 := by
    have h:=isProbabilityMeasure_iff.mp s.probability
    rwa [densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have sub : levelAbove s.density a ⊆ {x|c≤f x} := fun x h=> ENNReal.ofReal_le_ofReal (le_of_lt h)
  have bound : c*volume (levelAbove s.density a)≤1 := by
    calc c*volume (levelAbove s.density a) ≤ c*volume {x|c≤f x} := by gcongr
         _ ≤ 1 := m.trans_eq mass
  intro inf
  simp [inf,mc] at bound

def levelVol (a : ℝ) := volume.real (levelAbove s.density a)

theorem levelVol_root (a b : ℝ) (pa : 0<s.levelVol a) (pb : 0<s.levelVol b)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) :
    u*(s.levelVol a)^((dim n)⁻¹)+v*(s.levelVol b)^((dim n)⁻¹) ≤ (s.levelVol (u*a+v*b))^((dim n)⁻¹) := by
  simpa [dim,levelVol] using InformationLevels.volume_root_bm (Nat.succ_ne_zero n)
    (s.level_convex a) (s.level_convex b) (s.level_convex (u*a+v*b))
    (s.level_finite a) (s.level_finite b) (s.level_finite (u*a+v*b)) pa pb hu hv sum (s.levels_combine a b hu.le hv.le sum)

end InformationSource
end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Filter Real Set
open scoped Topology

/-- Add an independent copy of the fixed noise, rescaled by t. -/
def perturbLaw (ν η : ProbabilityMeasure ℝ) (t : ℝ) : ProbabilityMeasure ℝ :=
  ((ν.prod (η.map (t*·))).map (fun z => z.1+z.2))

theorem perturbLaw_converges {ν : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (η : ProbabilityMeasure ℝ) {t : ℕ→ℝ}
    (vanish : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n=>perturbLaw (ν n) η (t n)) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro x
  have hx := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp weak x
  have ht : Tendsto (fun n=>t n*x) atTop (𝓝 0) := by simpa using vanish.mul_const x
  have hnoise : Tendsto (fun n=>charFun (η : Measure ℝ) (t n*x)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_charFun (μ:=(η : Measure ℝ))).continuousAt.tendsto.comp ht
  have eq (n : ℕ) : charFun (perturbLaw (ν n) η (t n) : Measure ℝ) x =
      charFun (ν n : Measure ℝ) x * charFun (η : Measure ℝ) (t n*x) := by
    change charFun (((ν n : Measure ℝ).prod ((η.map (t n*·)) : Measure ℝ)).map (fun z=>z.1+z.2)) x = _
    rw [ProbabilityTheory.charFun_map_add_prod_eq_mul,Pi.mul_apply,ProbabilityMeasure.toMeasure_map,charFun_map_mul]
  simpa only [eq,mul_one] using hx.mul hnoise

end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
theorem affine_volume_image (c : ℝ) {r : ℝ} (hr : 0<r) :
    volume.map (fun y : ℝ=>r⁻¹*(y-c))=(ENNReal.ofReal r) • volume := by
  have hf : (fun y : ℝ=>r⁻¹*(y-c)) = (r⁻¹*·) ∘ (fun y => -c+y) := by funext y;dsimp;ring
  rw [hf,←Measure.map_map (g:=(r⁻¹*·)) (f:=fun y : ℝ => -c+y) (measurable_const_mul _) (measurable_const.add measurable_id),
    (measurePreserving_add_left volume (-c)).map_eq,Real.map_volume_mul_left (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr]

theorem affine_density_image (c : ℝ) {r : ℝ} (hr : 0<r) {q : ℝ→ℝ≥0∞} (mq : Measurable q) :
    (volume.withDensity q).map (fun y : ℝ=>r⁻¹*(y-c))=
      volume.withDensity (fun z => ENNReal.ofReal r*q (c+r*z)) := by
  let S (y : ℝ) := r⁻¹*(y-c)
  let T (z : ℝ) := c+r*z
  have mS : Measurable S := measurable_const.mul (measurable_id.sub measurable_const)
  have mT : Measurable T := measurable_const.add (measurable_const.mul measurable_id)
  have E : (q ∘ T) ∘ S=q := by
    funext y
    dsimp [S,T]
    congr 1;field_simp;ring
  have h:=weighted_image volume mS (mq.comp mT)
  rw [E,show volume.map S=_ from affine_volume_image c hr,withDensity_smul_measure,←withDensity_smul _ (mq.comp mT)] at h
  exact h

namespace InformationSource
variable {n : ℕ} (s : InformationSource n)

def entropy := ∫y,information s.density y ∂densityMeasure s.density
def levelArg (z : ℝ) := s.entropy+sqrt (dim n)*z
def smoothedDensity (z : ℝ) := sqrt (dim n)*exp (-s.levelArg z)*s.levelVol (s.levelArg z)

theorem level_measurable : Measurable (fun a=>volume (levelAbove s.density a)) := by
  apply Monotone.measurable
  intro a b hab
  apply measure_mono
  intro x hx
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hab)) hx

theorem smoothedDensity_law :
    (perturbLaw s.law ⟨exponentialLaw,exp_prob⟩ (sqrt (dim n))⁻¹ : Measure ℝ)=densityMeasure s.smoothedDensity := by
  letI:=exp_prob
  letI:=s.probability
  let r := sqrt (dim n)
  have hr : 0<r := Real.sqrt_pos.mpr (by unfold dim;positivity)
  let S (y : ℝ) := r⁻¹*(y-s.entropy)
  let I (x : Space n) := information s.density x
  have mS : Measurable S := measurable_const.mul (measurable_id.sub measurable_const)
  have mI : Measurable I := s.measurable.log.neg
  have mz : Measurable s.centered := (mI.sub measurable_const).div_const _
  have noise : Measurable (r⁻¹*·) := measurable_const_mul _
  let P := (densityMeasure s.density).prod exponentialLaw
  have eq : (perturbLaw s.law ⟨exponentialLaw,exp_prob⟩ r⁻¹ : Measure ℝ) =
      (P.map (fun z=>I z.1+z.2)).map S := by
    change (((densityMeasure s.density).map s.centered).prod (exponentialLaw.map (r⁻¹*·))).map (fun z=>z.1+z.2)=_
    rw [Measure.map_prod_map _ _ mz noise,Measure.map_map (g:=fun z : ℝ×ℝ => z.1+z.2) (measurable_fst.add measurable_snd) (mz.prodMap noise),
      Measure.map_map (f:=fun z : Space n×ℝ => I z.1+z.2) mS ((mI.comp measurable_fst).add measurable_snd)]
    congr 1;funext z;dsimp [Function.comp_def,InformationSource.centered,S,I,entropy,r]
    ring
  rw [eq,show P.map (fun z=>I z.1+z.2)=_ from smoothed_information s.measurable s.nonnegative,
    show S=(fun y=>r⁻¹*(y-s.entropy)) from rfl,
    affine_density_image s.entropy hr (q:=fun a=>ENNReal.ofReal (exp (-a))*volume (levelAbove s.density a)) (((measurable_id.neg.exp).ennreal_ofReal).mul s.level_measurable)]
  congr 1;funext z
  change ENNReal.ofReal r*(ENNReal.ofReal (exp (-s.levelArg z))*volume (levelAbove s.density (s.levelArg z)))=
    ENNReal.ofReal (r*exp (-s.levelArg z)*s.levelVol (s.levelArg z))
  rw [ENNReal.ofReal_mul (mul_nonneg hr.le (exp_pos _).le),ENNReal.ofReal_mul hr.le,
    levelVol,Measure.real,ENNReal.ofReal_toReal (s.level_finite _),mul_assoc]

end InformationSource
end InformationFluctuations
end

section
namespace InformationFluctuations.InformationSource
open MeasureTheory Real Set Filter
open scoped Topology

variable {n : ℕ} (s : InformationSource n)

theorem levelArg_mix (x y : ℝ) {u v : ℝ} (sum : u+v=1) :
    s.levelArg (u*x+v*y)=u*s.levelArg x+v*s.levelArg y := by
  unfold levelArg
  linear_combination -s.entropy*sum

theorem level_nonnegative (a : ℝ) : 0≤s.levelVol a := ENNReal.toReal_nonneg

theorem profile_positive (z : ℝ) :
    0<s.smoothedDensity z ↔ 0<s.levelVol (s.levelArg z) := by
  unfold smoothedDensity
  exact mul_pos_iff_of_pos_left (mul_pos (sqrt_pos.mpr (by unfold dim;positivity)) (exp_pos _))

theorem root_profile_concave : ConcaveOn ℝ {z | 0<s.smoothedDensity z}
    (fun z=>(s.levelVol (s.levelArg z))^((dim n)⁻¹)) := by
  have D : 0<dim n := by unfold dim;positivity
  have cmp {x y : ℝ} (hx : 0<s.smoothedDensity x) (hy : 0<s.smoothedDensity y)
      {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) :=
    s.levelVol_root (s.levelArg x) (s.levelArg y) ((s.profile_positive x).mp hx)
      ((s.profile_positive y).mp hy) hu hv sum
  constructor
  · intro x hx y hy u v hu hv sum
    change 0<s.smoothedDensity (u*x+v*y)
    rcases hu.eq_or_lt with e|pau
    · subst u;simp_all
    rcases hv.eq_or_lt with e|pav
    · subst v;simp_all
    apply (s.profile_positive _).mpr
    have h:=cmp hx hy pau pav sum
    rw [←s.levelArg_mix _ _ sum] at h
    by_contra! hz
    have zero:=le_antisymm hz (s.level_nonnegative _)
    rw [zero,Real.zero_rpow (inv_ne_zero D.ne')] at h
    exact (not_lt_of_ge h) (add_pos (mul_pos pau (Real.rpow_pos_of_pos ((s.profile_positive _).mp hx) _))
      (mul_pos pav (Real.rpow_pos_of_pos ((s.profile_positive _).mp hy) _)))
  · intro x hx y hy u v hu hv sum
    rcases hu.eq_or_lt with e|pau
    · subst u;simp_all
    rcases hv.eq_or_lt with e|pav
    · subst v;simp_all
    simpa only [smul_eq_mul,s.levelArg_mix x y sum] using cmp hx hy pau pav sum

theorem profile_identity (z : ℝ) (hp : 0<s.smoothedDensity z) :
    exp ((sqrt (dim n))⁻¹*z+((sqrt (dim n))⁻¹)^2*log (s.smoothedDensity z)) =
      exp ((dim n)⁻¹*(log (sqrt (dim n))-s.entropy))*(s.levelVol (s.levelArg z))^((dim n)⁻¹) := by
  let r := sqrt (dim n)
  have hd : 0<dim n := by unfold dim;positivity
  have hr : 0<r := sqrt_pos.mpr hd
  have hr2 : r^2=dim n := sq_sqrt hd.le
  have hp' := (s.profile_positive z).mp hp
  rw [Real.rpow_def_of_pos hp',←Real.exp_add]
  congr 1
  rw [smoothedDensity,Real.log_mul (mul_ne_zero hr.ne' (exp_pos _).ne') hp'.ne',
    Real.log_mul hr.ne' (exp_pos _).ne',Real.log_exp,levelArg]
  change r⁻¹*z+(r⁻¹)^2*(log r+ -(s.entropy+r*z)+log (s.levelVol (s.levelArg z)))=_
  have ids : (dim n)⁻¹=(r⁻¹)^2 := by rw [←hr2,inv_pow]
  change _=(dim n)⁻¹*(log r-s.entropy)+log (s.levelVol (s.levelArg z))*(dim n)⁻¹
  rw [ids]
  field_simp
  <;> ring

theorem exponential_profile_concave : ConcaveOn ℝ {z | 0<s.smoothedDensity z}
    (fun z=>exp ((sqrt (dim n))⁻¹*z+((sqrt (dim n))⁻¹)^2*log (s.smoothedDensity z))) := by
  let C := exp ((dim n)⁻¹*(log (sqrt (dim n))-s.entropy))
  have h:=s.root_profile_concave.smul (c:=C) (exp_pos _).le
  apply h.congr
  intro x hx
  exact (s.profile_identity x hx).symm

end InformationFluctuations.InformationSource
end

section
namespace InformationFluctuations.InformationSource
open Filter MeasureTheory Real Set InformationDensityLimits
open scoped ENNReal Topology
variable {n : ℕ} (s : InformationSource n)

theorem smoothed_measurable : Measurable s.smoothedDensity := by
  have mA : Measurable s.levelArg := measurable_const.add (measurable_const.mul measurable_id)
  exact (measurable_const.mul mA.neg.exp).mul (s.level_measurable.ennreal_toReal.comp mA)

theorem smoothed_nonneg (x : ℝ) : 0≤s.smoothedDensity x :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le) (s.level_nonnegative _)

theorem smoothed_log_concave : ConcaveOn ℝ {x|0<s.smoothedDensity x} (fun x=>log (s.smoothedDensity x)) := by
  let t := (sqrt (dim n))⁻¹
  let F (x : ℝ):=exp (t*x+t^2*log (s.smoothedDensity x))
  have shape : ConcaveOn ℝ _ F := s.exponential_profile_concave
  refine ⟨shape.1,?_⟩
  intro x hx y hy a b ha hb sum
  have pos : 0<a*F x+b*F y := by
    rcases ha.eq_or_lt with e|hp
    · subst a;simp_all [F,Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (exp_pos _)) (mul_nonneg hb (exp_pos _).le)
  have cm := shape.2 hx hy ha hb sum
  have lm:=strictConcaveOn_log_Ioi.concaveOn.2 (show F x∈Ioi 0 from exp_pos _) (show F y∈Ioi 0 from exp_pos _) ha hb sum
  simp only [smul_eq_mul] at cm lm ⊢
  have H:=lm.trans (Real.log_le_log pos cm)
  simp only [F,Real.log_exp] at H
  have H' : t^2*(a*log (s.smoothedDensity x)+b*log (s.smoothedDensity y))≤t^2*log (s.smoothedDensity (a*x+b*y)) := by linarith only [H]
  exact (mul_le_mul_iff_right₀ (show 0<t^2 by dsimp [t,dim];positivity)).mp H'

theorem smoothed_is_density : Density s.smoothedDensity := by
  let ν:=perturbLaw s.law ⟨exponentialLaw,exp_prob⟩ (sqrt (dim n))⁻¹
  have law : (ν : Measure ℝ)=densityMeasure s.smoothedDensity := s.smoothedDensity_law
  have prob : IsProbabilityMeasure (densityMeasure s.smoothedDensity) := law ▸ ν.property
  haveI := prob
  have int := (density_integrable s.smoothed_measurable s.smoothed_nonneg (fun _=>1)).mp (integrable_const (1:ℝ))
  have mass:=density_real_set s.smoothed_measurable s.smoothed_nonneg MeasurableSet.univ
  refine ⟨s.smoothed_nonneg,by simpa using int,by simpa using mass.symm,s.smoothed_log_concave⟩

end InformationFluctuations.InformationSource
end

section
namespace InformationFluctuations
open MeasureTheory Set Real Filter InformationDensityLimits
open scoped Topology
theorem dirac_of_empty_bracket {μ : ProbabilityMeasure ℝ} (empty : ¬(bracket μ).Nonempty) :
    ∃x,(μ : Measure ℝ)=Measure.dirac x := by
  obtain ⟨x,hx⟩:=Measure.nonempty_support (μ:= (μ : Measure ℝ)) (by exact MeasureTheory.IsProbabilityMeasure.ne_zero _)
  have sing (y : ℝ) (hy : y∈(μ : Measure ℝ).support) : y=x := by
    rcases lt_trichotomy x y with h|rfl|h
    · exact (empty ⟨(x+y)/2,bracket_of_support hx hy (by linarith) (by linarith)⟩).elim
    · rfl
    · exact (empty ⟨(x+y)/2,bracket_of_support hy hx (by linarith) (by linarith)⟩).elim
  have eq : (id : ℝ→ℝ)=ᵐ[(μ : Measure ℝ)] (fun _=>x) := (show ∀ᵐ y ∂(μ : Measure ℝ),y∈(μ : Measure ℝ).support from Measure.support_mem_ae).mono sing
  exact ⟨x,by simpa using Measure.map_congr eq⟩

/-- Every nondegenerate weak limit admits a Lebesgue density whose log plus
the standard Gaussian quadratic is concave. This statement makes no a priori
regularity or strict-positivity assumption on the source densities. -/
theorem necessary_gaussian_shape {μ : ProbabilityMeasure ℝ} (h : WeakInfoLimit μ) :
    (∃x,(μ : Measure ℝ)=Measure.dirac x) ∨ ∃ q : ℝ→ℝ,Measurable q ∧ (∀x,0≤q x) ∧
      (μ : Measure ℝ)=densityMeasure q ∧ ConcaveOn ℝ {x|0<q x} (fun x=>log (q x)+x^2/2) := by
  by_cases ne:(bracket μ).Nonempty
  · right
    obtain ⟨d,s,grow,weak⟩:=h
    let t (n : ℕ):=shortStep (d n)
    let η : ProbabilityMeasure ℝ:=⟨exponentialLaw,exp_prob⟩
    let ν (n : ℕ):=perturbLaw (s n).law η (t n)
    let p (n : ℕ):=(s n).smoothedDensity
    have time : Tendsto t atTop (𝓝 0) := shortStep_limit.comp grow
    have nw : Tendsto ν atTop (𝓝 μ) := perturbLaw_converges weak η time
    have law (n : ℕ) : (ν n : Measure ℝ)=densityMeasure (p n) := (s n).smoothedDensity_law
    obtain ⟨q,mq,nq,μq,support,lim⟩:=identify_limit_density nw law (fun n=>(s n).smoothed_is_density)
      (fun n=>(s n).smoothed_measurable) ne
    refine ⟨q,mq,nq,μq,?_⟩
    apply InformationLimits.gaussian_curvature_of_profile (support ▸ bracket_convex μ) (fun n=>shortStep_pos (d n)) time
      (u:=fun n x=>log (p n x)) (D:=fun n=>{x|0<p n x})
    · intro x hx
      exact (lim x (support ▸ hx)).eventually (lt_mem_nhds hx)
    · exact fun n=>(s n).exponential_profile_concave
    · intro x hx
      exact (lim x (support ▸ hx)).log hx.ne'
  · exact Or.inl (dirac_of_empty_bracket ne)

end InformationFluctuations
end

section
namespace InformationDensityLimits
open MeasureTheory Real Set Filter InformationFluctuations
open scoped Topology
variable {p : ℝ→ℝ}

theorem Density.reflect (d : Density p) : Density (fun z=>p (-z)) := by
  refine ⟨fun z=>d.nonneg _,?_,?_,?_⟩
  · exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb measurableEmbedding_neg |>.mpr d.integrable
  · simpa only [integral_neg_eq_self] using d.mass
  · refine ⟨?_,?_⟩
    · intro a ha b hb u v hu hv hsum
      have h:=d.shape.1 ha hb hu hv hsum
      change 0<p (u*(-a)+v*(-b)) at h
      change 0<p (-(u*a+v*b))
      simpa only [smul_eq_mul,mul_neg,←neg_add] using h
    · intro a ha b hb u v hu hv hsum
      have h:=d.shape.2 ha hb hu hv hsum
      simpa only [smul_eq_mul,mul_neg,←neg_add] using h

/-- An anchor with positive height in a bounded interval and a unit integral
give an exponential upper bound on the right tail, uniformly in the density. -/
theorem density_right_tail (d : Density p) {m R A z x : ℝ} (hm : 0<m) (hR : 0<R)
    (hA : A=R+1+4/m) (hz : z∈Ioo (-R) R) (hpz : m≤p z) (hx : A<x) :
    p x≤exp (log (m/2)+(log 2/(A+R))*A)*exp (-(log 2/(A+R))*x) := by
  let c:=log 2/(A+R)
  have wid : 0<4/m := by positivity
  have hA0 : 0<A+R := by linarith
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) hA0
  have cd : c*(A+R)=log 2 := div_mul_cancel₀ _ hA0.ne'
  have bA : R+1<A := by linarith
  obtain ⟨w,hw,lo⟩ : ∃w∈Icc (R+1) A,p w<m/2 := by
    by_contra! bad
    have bound:=density_rectangle d (x:=R+1) (y:=A) (c:=m/2) (by rwa [uIcc_of_le bA.le])
    rw [abs_of_nonneg (sub_nonneg.mpr bA.le),hA] at bound
    have eq : m/2*(R+1+4/m-(R+1))=2 := by field_simp;ring
    linarith
  have zw : z<w := by linarith [hw.1,hz.2]
  have wx : w<x := hw.2.trans_lt hx
  by_cases px : 0<p x
  · have pz :=hm.trans_le hpz
    have pw : 0<p w := d.shape.1.segment_subset pz px (by rw [segment_eq_uIcc,uIcc_of_le (zw.trans wx).le];exact ⟨zw.le,wx.le⟩)
    have slope:=d.shape.slope_anti_adjacent pz px zw wx
    change (log (p x)-log (p w))/(x-w)≤(log (p w)-log (p z))/(w-z) at slope
    have lw : log (p w)≤log (m/2) := Real.log_le_log pw lo.le
    have lz := Real.log_le_log hm hpz
    have log2 : log (m/2)=log m-log 2 := Real.log_div hm.ne' (by norm_num)
    have s : (log (p w)-log (p z))/(w-z)≤ -c := (div_le_iff₀ (sub_pos.mpr zw)).mpr (by
      nlinarith only [lw,lz,log2,cd,mul_nonneg hc.le (show 0≤A+R-(w-z) by linarith [hw.2,hz.1])])
    rw [←Real.exp_add,←Real.exp_log px]
    apply Real.exp_le_exp.mpr
    change log (p x)≤log (m/2)+c*A+-c*x
    nlinarith only [(div_le_iff₀ (sub_pos.mpr wx)).mp (slope.trans s),lw,mul_nonneg hc.le (sub_nonneg.mpr hw.2)]
  · exact (not_lt.mp px).trans (by positivity)

theorem weak_uniform_tails {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n)) :
    ∃A K c : ℝ,0<A ∧ 0<K ∧ 0<c ∧ ∀ᶠ n in atTop,∀x,A < |x|→p n x≤K*exp (-c*|x|) := by
  obtain ⟨y,hy⟩:=Measure.nonempty_support (μ:= (μ : Measure ℝ)) (IsProbabilityMeasure.ne_zero _)
  let R:=|y|+1
  have hR : 0<R := by dsimp [R];positivity
  have nR : -R<y := by dsimp [R];linarith [neg_le_abs y]
  have yR : y<R := by dsimp [R];linarith [le_abs_self y]
  obtain ⟨m,hm,found⟩:=weak_anchor weak law dens mp (nR.trans yR)
    ((Measure.mem_support_iff_forall y).mp hy _ (Ioo_mem_nhds nR yR))
  let A:=R+1+4/m
  let c:=log 2/(A+R)
  have pos : 0<A := by dsimp [A];positivity
  refine ⟨A,exp (log (m/2)+c*A),c,pos,exp_pos _,div_pos (Real.log_pos (by norm_num)) (add_pos pos hR),?_⟩
  filter_upwards [found] with n hn
  obtain ⟨z,hz,hp⟩:=hn
  intro x hx
  by_cases h : 0≤x
  · rw [abs_of_nonneg h] at hx ⊢;exact density_right_tail (dens n) hm hR rfl hz hp hx
  · rw [abs_of_neg (lt_of_not_ge h)] at hx ⊢
    have hz' : -z∈Ioo (-R) R := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    simpa only [neg_neg] using density_right_tail (dens n).reflect hm hR rfl hz' (by simpa using hp) hx

end InformationDensityLimits
end

section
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
end

section
namespace InformationDensityLimits
open Set MeasureTheory Real Filter InformationFluctuations
open scoped Topology BoundedContinuousFunction

def clip (R : ℝ) (hR : 0≤R) : ℝ→ᵇℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun x=>max (-R) (min x R),continuous_const.max (continuous_id.min continuous_const)⟩ (2*R)
  (fun x y=>by
    change dist (max (-R) (min x R)) (max (-R) (min y R))≤_
    rw [Real.dist_eq,abs_le];constructor <;> grind)

theorem clip_error {R : ℝ} (hR : 0≤R) (x : ℝ) : |x-clip R hR x|=excess R x := by
  change |x-max (-R) (min x R)|=max (|x|-R) 0
  rcases le_or_gt x (-R) with lo|lo
  · rw [min_eq_left (by linarith),max_eq_left lo,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),max_eq_left (by linarith)];ring
  · rcases le_or_gt x R with hi|hi
    · rw [min_eq_left hi,max_eq_right lo.le,sub_self,abs_zero,max_eq_right (by rw [sub_nonpos,abs_le];exact ⟨lo.le,hi⟩)]
    · rw [min_eq_right hi.le,max_eq_right (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),max_eq_left (by linarith)]

theorem mean_clip_error {μ : ProbabilityMeasure ℝ} (int : Integrable id (μ : Measure ℝ)) {R : ℝ} (hR : 0≤R) :
    |(∫x,x ∂(μ : Measure ℝ))-(∫x,clip R hR x ∂(μ : Measure ℝ))| ≤ ∫x,excess R x ∂(μ : Measure ℝ) := by
  rw [←integral_sub (f:=fun x : ℝ=>x) int ((clip R hR).integrable (μ:= (μ : Measure ℝ)))]
  simpa only [clip_error] using (abs_integral_le_integral_abs (μ:= (μ : Measure ℝ)) (f:=fun x=>x-clip R hR x))

theorem limit_excess {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} (weak : Tendsto ν atTop (𝓝 μ))
    (int : ∀n,Integrable id (ν n : Measure ℝ)) {R ε : ℝ} (hR : 0≤R)
    (tail : ∀ᶠ n in atTop,(∫x,excess R x ∂(ν n : Measure ℝ))≤ε) (he : 0≤ε) :
    Integrable id (μ : Measure ℝ) ∧ (∫x,excess R x ∂(μ : Measure ℝ))≤ε := by
  have lim:=lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (excess_continuous R) (fun x=>(excess_bounds hR x).1)
    (fun G hg=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto (G:=G) weak hg)
  have bound : (∫⁻x,ENNReal.ofReal (excess R x) ∂(μ : Measure ℝ))≤ENNReal.ofReal ε := by
    apply lim.trans (liminf_le_of_frequently_le' (tail.mono (fun n hn=>?_)).frequently)
    rw [←ofReal_integral_eq_lintegral_ofReal (excess_integrable (int n) hR) (ae_of_all _ (fun x=>(excess_bounds hR x).1))]
    exact ENNReal.ofReal_le_ofReal hn
  have ie : Integrable (excess R) (μ : Measure ℝ) := by
    refine ⟨(excess_continuous R).measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (excess_bounds hR _).1] using bound.trans_lt ENNReal.ofReal_lt_top
  have ii : Integrable id (μ : Measure ℝ) := by
    apply ((integrable_const R).add ie).mono' measurable_id.aestronglyMeasurable
    filter_upwards with x
    change |x|≤R+max (|x|-R) 0
    linarith [le_max_left (|x|-R) 0]
  rw [←ofReal_integral_eq_lintegral_ofReal ie (ae_of_all _ (fun x=>(excess_bounds hR x).1))] at bound
  exact ⟨ii,(ENNReal.ofReal_le_ofReal_iff he).mp bound⟩

theorem weak_mean_zero {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n)) (int : ∀n,Integrable id (ν n : Measure ℝ))
    (means : Tendsto (fun n=>∫x,x ∂(ν n : Measure ℝ)) atTop (𝓝 0)) :
    Integrable id (μ : Measure ℝ) ∧ (∫x,x ∂(μ : Measure ℝ))=0 := by
  have small {ε : ℝ} (he : 0<ε) := excess_small weak law dens mp int he
  obtain ⟨R,hR,tail⟩:=small zero_lt_one
  refine ⟨(limit_excess weak int hR tail zero_le_one).1,?_⟩
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! positive
  let ε:=|(∫x,x ∂(μ : Measure ℝ))|/3
  have he : 0<ε := by dsimp [ε];positivity
  obtain ⟨K,hK,approx⟩:=small he
  obtain ⟨ii,err⟩:=limit_excess weak int hK approx he.le
  let f:=clip K hK
  have conv:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak f
  have lb := le_of_tendsto (means.sub conv).abs (approx.mono (fun n hn=>(mean_clip_error (int n) hK).trans hn))
  have first: |(∫x,x ∂(μ : Measure ℝ))-(∫x,f x ∂(μ : Measure ℝ))|≤ε := (mean_clip_error ii hK).trans err
  have second : |∫x,f x ∂(μ : Measure ℝ)|≤ε := by simpa using lb
  have triangle:=abs_add_le ((∫x,x ∂(μ : Measure ℝ))-(∫x,f x ∂(μ : Measure ℝ))) (∫x,f x ∂(μ : Measure ℝ))
  rw [sub_add_cancel] at triangle
  dsimp [ε] at first second
  linarith
end InformationDensityLimits
end

section
namespace InformationFluctuations
open Real Set MeasureTheory
open scoped ENNReal

theorem exponential_integrable : Integrable id exponentialLaw := by
  let p : ℝ→ℝ:=(Ioi 0).indicator (fun z=>exp (-z))
  have mp : Measurable p := (measurable_id.neg.exp).indicator measurableSet_Ioi
  have np (z) : 0≤p z := indicator_nonneg (fun _ _=>(exp_pos _).le) _
  have law : exponentialLaw=densityMeasure p := by
    unfold exponentialLaw densityMeasure
    congr 1;funext z
    by_cases h:0<z <;> simp [p,indicator_apply,exponentialKernel,h,ENNReal.ofReal]
  rw [law,density_integrable mp np]
  have ig:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  have g : IntegrableOn (fun x : ℝ=>exp (-x)*x) (Ioi 0) := by simpa [mul_comm] using ig
  apply g.integrable_indicator measurableSet_Ioi |>.congr
  filter_upwards with x;by_cases h:0<x <;> simp [p,indicator_apply,h]

theorem source_mean {n : ℕ} (s : InformationSource n) :
    Integrable id (s.law : Measure ℝ) ∧ (∫x,x ∂(s.law : Measure ℝ))=0 := by
  haveI:=s.probability
  have mz : Measurable s.centered := (s.measurable.log.neg.sub measurable_const).div_const _
  have iz : Integrable s.centered (densityMeasure s.density) := (s.integrable.sub (integrable_const _)).div_const _
  change Integrable id ((densityMeasure s.density).map s.centered) ∧ (∫x,x ∂(densityMeasure s.density).map s.centered)=_
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable mz.aemeasurable).mpr iz,?_⟩
  rw [integral_map (f:=fun z : ℝ=>z) mz.aemeasurable measurable_id.aestronglyMeasurable]
  simp [InformationSource.centered,integral_div,integral_sub s.integrable (integrable_const _)]

theorem perturbed_mean (ν η : ProbabilityMeasure ℝ) (hν : Integrable id (ν : Measure ℝ))
    (hη : Integrable id (η : Measure ℝ)) (t : ℝ) :
    Integrable id (perturbLaw ν η t : Measure ℝ) ∧
      (∫x,x ∂(perturbLaw ν η t : Measure ℝ))=(∫x,x ∂(ν : Measure ℝ))+t*(∫y,y ∂(η : Measure ℝ)) := by
  let scaled :=η.map (t*·)
  have ms : Measurable (fun x : ℝ=>t*x) := measurable_const.mul measurable_id
  have ia : Integrable id (scaled : Measure ℝ) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable ms.aemeasurable).mpr (hη.const_mul _)
  have l := hν.comp_fst (ν:= (scaled : Measure ℝ))
  have r := ia.comp_snd (μ:= (ν : Measure ℝ))
  have ma : Measurable (fun z : ℝ×ℝ=>z.1+z.2) := measurable_fst.add measurable_snd
  change Integrable id (((ν : Measure ℝ).prod (scaled : Measure ℝ)).map _) ∧ _
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable ma.aemeasurable).mpr (l.add r),?_⟩
  change (∫x,x ∂((ν : Measure ℝ).prod (scaled : Measure ℝ)).map (fun z=>z.1+z.2))=_
  rw [integral_map (f:=fun z : ℝ=>z) ma.aemeasurable measurable_id.aestronglyMeasurable,integral_add (f:=fun z : ℝ×ℝ=>z.1) (g:=fun z=>z.2) l r,integral_fun_fst (fun x : ℝ=>x),integral_fun_snd (fun x : ℝ=>x)]
  simp only [probReal_univ,one_smul]
  congr 1
  exact (integral_map ms.aemeasurable measurable_id.aestronglyMeasurable).trans (integral_const_mul ..)
end InformationFluctuations
end

section
namespace InformationFluctuations
open MeasureTheory Real Filter InformationDensityLimits
open scoped Topology
theorem weak_info_center {μ : ProbabilityMeasure ℝ} (h : WeakInfoLimit μ) :
    Integrable id (μ : Measure ℝ) ∧ (∫x,x ∂(μ : Measure ℝ))=0 := by
  obtain ⟨d,s,grow,weak⟩:=h
  let t (n : ℕ):=shortStep (d n)
  let η : ProbabilityMeasure ℝ:=⟨exponentialLaw,exp_prob⟩
  let ν (n : ℕ):=perturbLaw (s n).law η (t n)
  let p (n : ℕ):=(s n).smoothedDensity
  have time : Tendsto t atTop (𝓝 0) := shortStep_limit.comp grow
  have nw : Tendsto ν atTop (𝓝 μ) := perturbLaw_converges weak η time
  have law (n : ℕ) : (ν n : Measure ℝ)=densityMeasure (p n) := (s n).smoothedDensity_law
  have mean (n : ℕ) := perturbed_mean (s n).law η (source_mean (s n)).1 exponential_integrable (t n)
  apply weak_mean_zero nw law (fun n=>(s n).smoothed_is_density) (fun n=>(s n).smoothed_measurable) (fun n=>(mean n).1)
  have eq (n : ℕ) : (∫x,x ∂(ν n : Measure ℝ))=t n*(∫y,y ∂(η : Measure ℝ)) := by
    rw [(mean n).2,(source_mean (s n)).2,zero_add]
  simpa only [eq,zero_mul] using time.mul_const (∫y,y ∂(η : Measure ℝ))

/-- The exact weak limits of centered information scaled by the square root of
dimension are the mass at zero and the centered standard-Gaussian densities
multiplied by arbitrary log-concave factors. -/
theorem weak_info_limit_iff {μ : ProbabilityMeasure ℝ} : WeakInfoLimit μ ↔ LimitTarget μ := by
  refine ⟨fun h=>?_,limit_target_realizable⟩
  obtain ⟨int,center⟩:=weak_info_center h
  obtain ⟨x,dirac⟩|⟨q,mq,nq,law,shape⟩:=necessary_gaussian_shape h
  · left
    simp only [dirac,integral_dirac] at center
    simpa [center] using dirac
  · exact Or.inr ⟨q,mq,nq,law,int,center,shape⟩
end InformationFluctuations
end
