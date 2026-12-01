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
