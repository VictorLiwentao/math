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
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.MeasureTheory.Measure.DiracProba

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

open ProbabilityTheory
def information {E : Type*} (ρ : E→ℝ) (x : E) := -Real.log (ρ x)
def standardized {E : Type*} [MeasureSpace E] (ρ : E→ℝ) (x : E) :=
  (information ρ x - ∫ y,information ρ y ∂densityMeasure ρ)/Real.sqrt (variance (information ρ) (densityMeasure ρ))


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
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real Set InformationFluctuations
open scoped ENNReal
def erlang (d : ℕ) := gammaMeasure ((d:ℝ)+1) 1
instance (d : ℕ) : IsProbabilityMeasure (erlang d) := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one

def erlangDensity (d : ℕ) := (Ioi (0:ℝ)).indicator (fun x=>exp (-x)*x^d/(d.factorial:ℝ))
theorem erlangDensity_meas (d : ℕ) : Measurable (erlangDensity d) := Measurable.indicator (by fun_prop) measurableSet_Ioi
theorem erlangDensity_nonneg (d : ℕ) (x : ℝ) : 0≤erlangDensity d x := indicator_nonneg (fun x (h : 0<x)=>by positivity) x

theorem erlang_density (d : ℕ) : erlang d=densityMeasure (erlangDensity d) := by
  apply withDensity_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  change ENNReal.ofReal (gammaPDFReal ((d:ℝ)+1) 1 x)=ENNReal.ofReal (erlangDensity d x)
  congr 1;rcases lt_or_gt_of_ne hx with lo|pos
  · simp [gammaPDFReal,erlangDensity,indicator_apply,lo.not_ge,not_lt.mpr lo.le]
  · simp [gammaPDFReal,erlangDensity,indicator_apply,pos,pos.le,Real.Gamma_nat_eq_factorial,div_eq_mul_inv];ring

theorem erlang_moment (d k : ℕ) :
    Integrable (fun x : ℝ=>x^k) (erlang d) ∧ (∫x,x^k ∂erlang d)=((d+k).factorial:ℝ)/(d.factorial:ℝ) := by
  rw [erlang_density,density_integral (erlangDensity_meas d) (erlangDensity_nonneg d),
    density_integrable (erlangDensity_meas d) (erlangDensity_nonneg d)]
  have eq : (fun x : ℝ=>erlangDensity d x*x^k)=(Ioi 0).indicator (fun x=>IsotropicRadius.gammaTerm (d+k) x/(d.factorial:ℝ)) := by
    funext x;by_cases h:0<x <;> simp [erlangDensity,indicator_apply,h,IsotropicRadius.gammaTerm,pow_add] <;> ring
  rw [eq,integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi,integral_div,IsotropicRadius.gamma_eval]
  exact ⟨(IsotropicRadius.gamma_integrable _).div_const _,rfl⟩

theorem erlang_stats (d : ℕ) : MemLp id 2 (erlang d) ∧ (∫x,x ∂erlang d)=(d:ℝ)+1 ∧ variance id (erlang d)=(d:ℝ)+1 := by
  have h1:=(erlang_moment d 1).2
  have h2:=erlang_moment d 2
  have fac : (d.factorial:ℝ)≠0:=by positivity
  have mean : (∫x,x ∂erlang d)=(d:ℝ)+1 := by simpa [Nat.factorial_succ,fac] using h1
  have lp : MemLp id 2 (erlang d) := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2.1
  refine ⟨lp,mean,?_⟩
  rw [variance_eq_sub lp]
  change (∫x,x^2 ∂erlang d)-(∫x,x ∂erlang d)^2=_
  rw [h2.2,mean,Nat.factorial_succ,Nat.factorial_succ];push_cast;field_simp;ring

theorem exponential_erlang : exponentialLaw=erlang 0 := by
  rw [erlang_density];unfold exponentialLaw
  apply withDensity_congr_ae
  filter_upwards with x
  by_cases p:0<x <;> simp [exponentialKernel,erlangDensity,indicator_apply,p,ENNReal.ofReal]

def shift (μ : Measure ℝ) (b : ℝ) := μ.map (fun x=>x+b)
theorem shift_density {p : ℝ→ℝ} (mp : Measurable p) (b : ℝ) :
    shift (densityMeasure p) b=densityMeasure (fun x=>p (x-b)) := by
  simpa [shift,densityMeasure,sub_eq_add_neg,add_comm] using affine_density_image (-b) (r:=1) zero_lt_one mp.real_toNNReal.coe_nnreal_ennreal

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) : IsProbabilityMeasure (shift μ b) :=
  (Measure.isProbabilityMeasure_map_iff (μ:=μ) (f:=fun x : ℝ=>x+b) (by fun_prop)).mpr inferInstance

theorem shift_stats {μ : Measure ℝ} [IsProbabilityMeasure μ] (lp : MemLp id 2 μ) (b : ℝ) :
    MemLp id 2 (shift μ b) ∧ (∫x,x ∂shift μ b)=(∫x,x ∂μ)+b ∧ variance id (shift μ b)=variance id μ := by
  have m : Measurable (fun x : ℝ=>x+b):=measurable_id.add measurable_const
  have int:=lp.integrable (by norm_num)
  refine ⟨(memLp_map_measure_iff measurable_id.aestronglyMeasurable m.aemeasurable).mpr (lp.add (memLp_const _)),?_,?_⟩
  · rw [shift,integral_map (f:=fun z : ℝ=>z) m.aemeasurable measurable_id.aestronglyMeasurable,integral_add (f:=fun x : ℝ=>x) (g:=fun _ : ℝ=>b) int (integrable_const _),integral_const];simp
  · rw [shift,variance_map measurable_id.aemeasurable m.aemeasurable]
    exact variance_add_const measurable_id.aestronglyMeasurable _

end InformationTransport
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
namespace InformationTransport
open MeasureTheory Real Set Filter ProbabilityTheory InformationFluctuations InformationDensityLimits
open scoped Topology ENNReal

theorem exp_second_integrable {c : ℝ} (hc : 0<c) : Integrable (fun x : ℝ=>x^2*exp (-c*|x|)) := by
  have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=2) (by norm_num) (by norm_num) hc
  have pos : IntegrableOn (fun x : ℝ=>x^2*exp (-c*|x|)) (Ioi 0) := by
    refine (show IntegrableOn (fun x : ℝ=>x^2*exp (-c*x)) (Ioi 0) from by simpa using h).congr_fun ?_ measurableSet_Ioi
    intro x hx;simp [abs_of_pos hx]
  rw [←integrableOn_univ,←@Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,pos⟩
  rw [←(Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def,neg_preimage,neg_Iio] using pos

theorem second_of_density {p : ℝ→ℝ} (mp : Measurable p) (d : Density p) [IsProbabilityMeasure (densityMeasure p)] :
    MemLp id 2 (densityMeasure p) := by
  let μ:ProbabilityMeasure ℝ:=⟨densityMeasure p,inferInstance⟩
  obtain ⟨A,K,c,hA,hK,hc,ev⟩:=weak_uniform_tails (ν:=fun _=>μ) (μ:=μ) tendsto_const_nhds
    (fun _=>rfl) (fun _=>d) (fun _=>mp)
  obtain ⟨_,tail⟩:=ev.exists
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  rw [density_integrable mp d.nonneg]
  have bound := (d.integrable.mul_const (A^2)).add ((exp_second_integrable hc).const_mul K)
  apply bound.mono' (by fun_prop)
  filter_upwards with x
  change ‖p x*x^2‖≤p x*A^2+K*(x^2*exp (-c*|x|))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.nonneg _) (sq_nonneg _))]
  by_cases small:|x|≤A
  · have z : x^2≤A^2 := by nlinarith [sq_abs x,mul_nonneg (sub_nonneg.mpr small) (show 0≤A+|x| by positivity)]
    exact (mul_le_mul_of_nonneg_left z (d.nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  · have t:=mul_le_mul_of_nonneg_right (tail x (lt_of_not_ge small)) (sq_nonneg x)
    have z:=mul_nonneg (d.nonneg x) (sq_nonneg A)
    nlinarith only [t,z]

theorem sourceFinite (n : ℕ) : Module.Finite ℝ (Space n) := inferInstance
theorem sourceBorel (n : ℕ) : BorelSpace (Space n) := inferInstance
attribute [local instance 2000] sourceFinite sourceBorel

variable {n : ℕ}
def layer (s : InformationSource n) := ((densityMeasure s.density).prod exponentialLaw).map (fun z=>information s.density z.1+z.2)
def layerDensity (s : InformationSource n) (x : ℝ) := exp (-x)*s.levelVol x
theorem layer_meas (s : InformationSource n) : Measurable (layerDensity s) :=
  measurable_id.neg.exp.mul s.level_measurable.ennreal_toReal
theorem layer_nonneg (s : InformationSource n) (x : ℝ) : 0≤layerDensity s x := mul_nonneg (exp_pos _).le measureReal_nonneg

theorem layer_eq_density (s : InformationSource n) : layer s=densityMeasure (layerDensity s) := by
  rw [layer,smoothed_information s.measurable s.nonnegative,densityMeasure]
  congr 1;funext x;change _=ENNReal.ofReal _
  rw [layerDensity,ENNReal.ofReal_mul (exp_pos _).le,InformationSource.levelVol,Measure.real,ENNReal.ofReal_toReal (s.level_finite _)]

instance layer_prob (s : InformationSource n) : IsProbabilityMeasure (layer s) := by
  letI:=s.probability;letI:=exp_prob
  exact (Measure.isProbabilityMeasure_map_iff (f:=fun z : Space n×ℝ=>information s.density z.1+z.2) ((s.measurable.log.neg.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance

theorem layerLp (s : InformationSource n) : MemLp id 2 (layer s) := by
  let r:=sqrt (dim n)
  have hr : 0<r:=Real.sqrt_pos.mpr (by unfold dim;positivity)
  let N:=fun x : ℝ=>r⁻¹*(x-s.entropy)
  have mN : Measurable N:=measurable_const.mul (measurable_id.sub measurable_const)
  have law : (layer s).map N=densityMeasure s.smoothedDensity := by
    rw [layer_eq_density,densityMeasure,affine_density_image s.entropy hr (layer_meas s).real_toNNReal.coe_nnreal_ennreal]
    congr 1;funext z;change ENNReal.ofReal r*ENNReal.ofReal (layerDensity s (s.entropy+r*z))=ENNReal.ofReal _
    rw [←ENNReal.ofReal_mul hr.le];congr 1;unfold layerDensity InformationSource.smoothedDensity InformationSource.levelArg;ring
  haveI : IsProbabilityMeasure (densityMeasure s.smoothedDensity) := law ▸ (Measure.isProbabilityMeasure_map_iff mN.aemeasurable).mpr (layer_prob s)
  have lp:=second_of_density s.smoothed_measurable s.smoothed_is_density
  rw [←law] at lp
  have U : MemLp N 2 (layer s) := (memLp_map_measure_iff measurable_id.aestronglyMeasurable mN.aemeasurable).mp lp
  apply MemLp.ae_eq ?_ ((U.const_mul r).add (memLp_const s.entropy))
  filter_upwards with x;change r*(r⁻¹*(x-s.entropy))+s.entropy=x;field_simp;ring

theorem layer_variance (s : InformationSource n) : variance id (layer s)=variance (information s.density) (densityMeasure s.density)+1 := by
  letI:=s.probability;letI:=exp_prob
  let I:=information s.density
  let P:= (densityMeasure s.density).prod exponentialLaw
  have mi : Measurable I := s.measurable.log.neg
  have ms : Measurable (fun z : Space n×ℝ=>I z.1+z.2):=(mi.comp measurable_fst).add measurable_snd
  have exp2 : MemLp id 2 exponentialLaw := exponential_erlang ▸ (erlang_stats 0).1
  have total : MemLp (fun z : Space n×ℝ=>I z.1+z.2) 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable ms.aemeasurable).mp (layerLp s)
  have first : MemLp (fun z : Space n×ℝ=>I z.1) 2 P := MemLp.ae_eq (ae_of_all _ (fun z=>by change (I z.1+z.2)-z.2=I z.1;ring)) (total.sub (exp2.comp_snd _))
  have lp : MemLp I 2 (densityMeasure s.density) := by
    have z : MemLp I 2 (P.map Prod.fst) := (memLp_map_measure_iff mi.aestronglyMeasurable measurable_fst.aemeasurable).mpr first
    simpa [P] using z
  rw [layer,variance_map measurable_id.aemeasurable ms.aemeasurable]
  change variance (fun z : Space n×ℝ=>I z.1+id z.2) P=_
  rw [variance_add_prod lp exp2,exponential_erlang,(erlang_stats 0).2.2];simp [I]

end InformationTransport
end

section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
def uniform : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
instance : IsProbabilityMeasure uniform := ⟨by simp [uniform,Real.volume_Ioo]⟩

def quantile (μ : Measure ℝ) (u : ℝ) := if u∈Ioo (0:ℝ) 1 then sInf {x | u≤cdf μ x} else 0

theorem quantile_le {μ : Measure ℝ} {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (x : ℝ) :
    quantile μ u≤x ↔ u≤cdf μ x := by
  have pos : 0<u:=hu.1
  have one : u<1:=hu.2
  have ne : ({a : ℝ | u≤cdf μ a} : Set ℝ).Nonempty := by
    obtain ⟨z,hz⟩:=((tendsto_cdf_atTop μ).eventually (lt_mem_nhds one)).exists
    exact ⟨z,hz.le⟩
  have bdd : BddBelow {a : ℝ | u≤cdf μ a} := by
    obtain ⟨z,hz⟩:=((tendsto_cdf_atBot μ).eventually (gt_mem_nhds pos)).exists
    exact ⟨z,fun a ha=>le_of_not_gt (fun h=>(not_lt_of_ge ha) ((monotone_cdf μ h.le).trans_lt hz))⟩
  rw [quantile,if_pos hu]
  constructor
  · intro h;by_contra! bad
    have near : ∀ᶠ y in 𝓝[>] x,cdf μ y<u := ((cdf μ).right_continuous x).mono (Ioi_subset_Ici_self) (gt_mem_nhds bad)
    have right : ∀ᶠ y in 𝓝[>] x,x<y := self_mem_nhdsWithin
    obtain ⟨y,hy,low⟩:=(right.and near).exists
    have lb : y≤sInf {a : ℝ|u≤cdf μ a} := le_csInf ne (fun z hz=>le_of_not_gt (fun l=>(not_lt_of_ge hz) ((monotone_cdf μ l.le).trans_lt low)))
    exact (not_lt_of_ge (lb.trans h)) hy
  · exact fun ok=>csInf_le bdd ok

theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  apply measurable_of_Iic;intro x
  have eq : quantile μ ⁻¹' Iic x=(Ioo 0 1 ∩ Iic (cdf μ x)) ∪ (if 0≤x then (Ioo 0 1)ᶜ else ∅) := by
    ext u;by_cases h:u∈Ioo (0:ℝ) 1
    · simp [h,quantile_le h]
    · simp [quantile,h]
  rw [eq];exact (measurableSet_Ioo.inter measurableSet_Iic).union (by split <;> measurability)

theorem quantile_map (μ : Measure ℝ) [IsProbabilityMeasure μ] : uniform.map (quantile μ)=μ := by
  apply Measure.ext_of_Iic;intro x
  rw [Measure.map_apply (measurable_quantile _) measurableSet_Iic,uniform,Measure.restrict_apply ((measurable_quantile _) measurableSet_Iic),←ofReal_cdf]
  by_cases h:cdf μ x=1
  · have eq : quantile μ ⁻¹' Iic x ∩ Ioo 0 1=Ioo 0 1 := by
      ext u;constructor
      · exact fun e=>e.2
      · intro e;exact ⟨(quantile_le e x).mpr (h ▸ e.2.le),e⟩
    rw [eq,h,Real.volume_Ioo];simp
  · have lt:=lt_of_le_of_ne (cdf_le_one μ x) h
    have eq : quantile μ ⁻¹' Iic x ∩ Ioo 0 1=Ioc 0 (cdf μ x) := by
      ext u;constructor
      · rintro ⟨hu,e⟩;exact ⟨e.1,(quantile_le e x).mp hu⟩
      · rintro ⟨pos,le⟩;have e : u∈Ioo (0:ℝ) 1:=⟨pos,le.trans_lt lt⟩;exact ⟨(quantile_le e x).mpr le,e⟩
    rw [eq,Real.volume_Ioc,sub_zero]

def joint (μ ν : Measure ℝ) := uniform.map (fun u=>(quantile μ u,quantile ν u))
theorem joint_marginals (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (joint μ ν).map Prod.fst=μ ∧ (joint μ ν).map Prod.snd=ν := by
  have m:= (measurable_quantile μ).prodMk (measurable_quantile ν)
  exact ⟨(Measure.map_map measurable_fst m).trans (quantile_map μ),(Measure.map_map measurable_snd m).trans (quantile_map ν)⟩

end InformationTransport
end

section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Set InformationFluctuations InformationDensityLimits

def OrderedCrossing (μ ν : Measure ℝ) :=
  ∀a b : ℝ,a≤b→cdf ν a<cdf μ a→cdf μ b<cdf ν b→False

theorem cdf_crossing {p q : ℝ→ℝ} (mp : Measurable p) (mq : Measurable q) (np : ∀x,0≤p x) (nq : ∀x,0≤q x)
    (ip : Integrable p) (iq : Integrable q) [IsProbabilityMeasure (densityMeasure p)] [IsProbabilityMeasure (densityMeasure q)]
    (cv : Convex ℝ {x | q x<p x}) : OrderedCrossing (densityMeasure p) (densityMeasure q) := by
  intro a b ab pos neg
  have P (t : ℝ) := (cdf_eq_real (densityMeasure p) t).trans (density_real_set mp np measurableSet_Iic)
  have Q (t : ℝ) := (cdf_eq_real (densityMeasure q) t).trans (density_real_set mq nq measurableSet_Iic)
  rw [P,Q] at pos neg
  have eqmass : (∫x,p x)=(∫x,q x) := by
    have m:=(density_real_set mp np MeasurableSet.univ).symm.trans (show (densityMeasure p).real univ=(densityMeasure q).real univ by simp)
    simpa using m.trans (density_real_set mq nq MeasurableSet.univ)
  have left : ∃z∈Iic a,q z<p z := by
    by_contra! no
    exact (not_lt_of_ge (setIntegral_mono_on ip.integrableOn iq.integrableOn measurableSet_Iic no)) pos
  have right : ∃z∈Ioi b,q z<p z := by
    by_contra! no
    have le:=setIntegral_mono_on ip.integrableOn iq.integrableOn measurableSet_Ioi no
    have x:=integral_add_compl (measurableSet_Iic (a:=b)) ip
    have y:=integral_add_compl (measurableSet_Iic (a:=b)) iq
    rw [compl_Iic] at x y;linarith
  obtain ⟨l,hl,L⟩:=left;obtain ⟨r,hr,R⟩:=right
  have middle:=setIntegral_mono_on iq.integrableOn ip.integrableOn (measurableSet_Ioc (a:=a) (b:=b))
    (fun z hz=>(cv.ordConnected.out L R (show z∈Icc l r from ⟨le_trans hl hz.1.le,le_trans hz.2 hr.le⟩)).le)
  have split (f : ℝ→ℝ) (h : Integrable f) : (∫z in Iic b,f z)=(∫z in Iic a,f z)+∫z in Ioc a b,f z := by
    rw [←Iic_union_Ioc_eq_Iic ab,setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc h.integrableOn h.integrableOn]
  rw [split _ ip,split _ iq] at neg;linarith

/-- Positive quantile discrepancies occur only at values of the first quantile
above all the negative discrepancies. -/
theorem separate_quantiles {μ ν : Measure ℝ} (h : OrderedCrossing μ ν) {u w : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (hp : quantile μ u<quantile ν u) (hn : quantile ν w<quantile μ w) : quantile μ w≤quantile μ u := by
  by_contra! bad
  let x:=quantile μ u
  let y:=max x (quantile ν w)
  have ylt : y<quantile μ w := max_lt bad hn
  have px : cdf ν x<u := lt_of_not_ge (fun z=>hp.not_ge ((quantile_le hu _).mpr z))
  have py : cdf μ y<w := lt_of_not_ge (fun z=>ylt.not_ge ((quantile_le hw _).mpr z))
  exact h x y (le_max_left ..) (px.trans_le ((quantile_le hu _).mp le_rfl)) (py.trans_le ((quantile_le hw _).mp (le_max_right ..)))

end InformationTransport
end

section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Set Filter
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}

theorem signed_integral {X D : Ω→ℝ} (hD : Integrable D m) (hm : (∫u,D u ∂m)=0)
    (prod : Integrable (fun u=>X u*D u) m)
    (order : ∀u v,D u<0→0<D v→X u≤X v) : 0≤∫u,X u*D u ∂m := by
  have zero (d : D=ᵐ[m] 0) : (∫u,X u*D u ∂m)=0 := by
    rw [←integral_zero Ω ℝ];apply integral_congr_ae
    filter_upwards [d] with u hu;simp [hu]
  by_cases plus:∃v,0<D v
  · by_cases minus:∃u,D u<0
    · obtain ⟨w,hw⟩:=plus;obtain ⟨z,hz⟩:=minus
      let B:=X '' {u | D u<0}
      have ne : B.Nonempty:=⟨X z,z,hz,rfl⟩
      have bounded : BddAbove B:=⟨X w,by rintro _ ⟨u,hu,rfl⟩;exact order u w hu hw⟩
      let c:=sSup B
      have sign (u : Ω) : 0≤X u*D u-c*D u := by
        rw [←sub_mul];rcases lt_trichotomy (D u) 0 with neg|eq|pos
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_csSup bounded ⟨u,neg,rfl⟩)) neg.le
        · simp [eq]
        · exact mul_nonneg (sub_nonneg.mpr (csSup_le ne (by rintro _ ⟨a,ha,rfl⟩;exact order a u ha pos))) pos.le
      have I:=integral_nonneg_of_ae (μ:=m) (ae_of_all _ sign)
      rwa [integral_sub prod (hD.const_mul c),integral_const_mul,hm,mul_zero,sub_zero] at I
    · push_neg at minus;rw [zero ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ minus) hD).mp hm)]
  · push_neg at plus
    have H : (fun u=> -D u)=ᵐ[m] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun u=>neg_nonneg.mpr (plus u))) hD.neg).mp (by rw [integral_neg,hm,neg_zero])
    rw [zero (by filter_upwards [H] with u hu;exact neg_eq_zero.mp hu)]

theorem squared_cost {X Y : Ω→ℝ} [IsProbabilityMeasure m] (hx : MemLp X 2 m) (hy : MemLp Y 2 m)
    (mean : (∫u,X u ∂m)=∫u,Y u ∂m) (order : ∀u w,Y u<X u→X w<Y w→X u≤X w) :
    (∫u,(Y u-X u)^2 ∂m) ≤ (∫u,(Y u)^2 ∂m)-(∫u,(X u)^2 ∂m) := by
  let D:=fun u=>Y u-X u
  have d : MemLp D 2 m:=hy.sub hx
  have dm : (∫u,D u ∂m)=0 := by rw [show D=fun u=>Y u-X u from rfl,integral_sub (hy.integrable (by norm_num)) (hx.integrable (by norm_num)),mean,sub_self]
  have xd := hx.integrable_mul d
  have sign := signed_integral (X:=X) (D:=D) (d.integrable (by norm_num)) dm xd (fun u w hu hw=>order u w (sub_neg.mp hu) (sub_pos.mp hw))
  have xx : Integrable (fun u=>(X u)^2) m := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  have yy : Integrable (fun u=>(Y u)^2) m := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  have eq (u : Ω) : (Y u-X u)^2=((Y u)^2-(X u)^2)-2*(X u*D u) := by dsimp [D];ring
  simp_rw [eq]
  rw [integral_sub (f:=fun u=>Y u^2-X u^2) (g:=fun u=>2*(X u*D u)) (yy.sub xx) (xd.const_mul 2),integral_sub yy xx,integral_const_mul];linarith

/-- A genuine joint law with the prescribed marginals attains the indicated
upper bound on quadratic cost whenever the cdfs cross in the prescribed order. -/
theorem cost_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : MemLp id 2 μ) (hy : MemLp id 2 ν) (mean : (∫x,x ∂μ)=∫x,x ∂ν) (ord : OrderedCrossing μ ν) :
    (∫z : ℝ×ℝ,(z.2-z.1)^2 ∂joint μ ν)≤(∫y,y^2 ∂ν)-(∫x,x^2 ∂μ) := by
  let X:=quantile μ;let Y:=quantile ν
  have mX : MeasurePreserving X uniform μ:=⟨measurable_quantile _,quantile_map _⟩
  have mY : MeasurePreserving Y uniform ν:=⟨measurable_quantile _,quantile_map _⟩
  have moments (m : Measure ℝ) [IsProbabilityMeasure m] (f : ℝ→ℝ) (mf : Measurable f) :
      (∫u,f (quantile m u) ∂uniform)=∫x,f x ∂m := by
    calc
      _=∫x,f x ∂uniform.map (quantile m) := (integral_map (measurable_quantile m).aemeasurable mf.aestronglyMeasurable).symm
      _=_ := by rw [quantile_map]
  have eq : (∫u,X u ∂uniform)=∫u,Y u ∂uniform :=
    (moments μ id measurable_id).trans (mean.trans (moments ν id measurable_id).symm)
  have sep (u w) (hn : Y u<X u) (hp : X w<Y w) : X u≤X w := by
    have valid {i} {m k : Measure ℝ} (e : quantile m i<quantile k i) : i∈Ioo (0:ℝ) 1 := by
      by_contra no;simp [quantile,no] at e
    exact separate_quantiles ord (valid hp) (valid hn) hp hn
  have bound:=squared_cost (m:=uniform) (X:=X) (Y:=Y) (hx.comp_measurePreserving mX) (hy.comp_measurePreserving mY) eq sep
  rw [joint,integral_map ((measurable_quantile μ).prodMk (measurable_quantile ν)).aemeasurable (by fun_prop)]
  exact bound.trans_eq (congrArg₂ (·-·) (moments ν (fun x=>x^2) (by fun_prop)) (moments μ (fun x=>x^2) (by fun_prop)))

end InformationTransport
end

section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real Set InformationFluctuations InformationDensityLimits

theorem erlang_shift_formula (d : ℕ) (hd : d≠0) (b x : ℝ) :
    erlangDensity d (x-b)=exp (-x)*(exp b/(d.factorial:ℝ))*(max (x-b) 0)^d := by
  unfold erlangDensity;by_cases p:0<x-b
  · simp only [indicator_of_mem (show x-b∈Ioi 0 from p),max_eq_left p.le]
    rw [show -(x-b)= -x+b by ring,Real.exp_add];ring
  · simp [indicator_apply,p,max_eq_right (le_of_not_gt p),hd]

theorem positive_region_convex {n : ℕ} (s : InformationSource n) (b : ℝ) :
    Convex ℝ {x | erlangDensity (n+1) (x-b)<layerDensity s x} := by
  let d:=n+1
  let c:=(exp b/(d.factorial:ℝ))^((d:ℝ)⁻¹)
  let g (x : ℝ):=s.levelVol x^((d:ℝ)⁻¹)
  have D : d≠0:=Nat.succ_ne_zero _
  have C : 0<c:=by dsimp [c];positivity
  have cpow : c^d=exp b/(d.factorial:ℝ):=Real.rpow_inv_natCast_pow (by positivity) D
  have test (x : ℝ) : erlangDensity d (x-b)<layerDensity s x ↔ c*max (x-b) 0<g x := by
    rw [erlang_shift_formula d D,layerDensity,←cpow,mul_assoc,←mul_pow,mul_lt_mul_iff_right₀ (exp_pos _)]
    have gpow : g x^d=s.levelVol x:=Real.rpow_inv_natCast_pow measureReal_nonneg D
    rw [←gpow];exact pow_lt_pow_iff_left₀ (mul_nonneg C.le (le_max_right ..)) (Real.rpow_nonneg measureReal_nonneg _) D
  have volpos (x : ℝ) (h : erlangDensity d (x-b)<layerDensity s x) : 0<s.levelVol x :=
    pos_of_mul_pos_right ((erlangDensity_nonneg _ _).trans_lt h) (exp_pos _).le
  intro x hx y hy u v hu hv sum
  change erlangDensity d ((u*x+v*y)-b)<layerDensity s (u*x+v*y)
  rcases hu.eq_or_lt with e|pu
  · subst u;rw [zero_add] at sum;simpa [sum] using hy
  rcases hv.eq_or_lt with e|pv
  · subst v;rw [add_zero] at sum;simpa [sum] using hx
  have conc : u*g x+v*g y≤g (u*x+v*y) := by
    simpa [g,d,dim] using s.levelVol_root x y (volpos x hx) (volpos y hy) pu pv sum
  have bound : max (u*x+v*y-b) 0≤u*max (x-b) 0+v*max (y-b) 0 := by
    apply max_le
    · have E : u*x+v*y-b=u*(x-b)+v*(y-b) := by nlinarith only [congrArg (·*b) sum]
      rw [E];exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) pu.le) (mul_le_mul_of_nonneg_left (le_max_left ..) pv.le)
    · exact add_nonneg (mul_nonneg pu.le (le_max_right ..)) (mul_nonneg pv.le (le_max_right ..))
  apply (test _).mpr
  have lt:=add_lt_add (mul_lt_mul_of_pos_left ((test _).mp hx) pu) (mul_lt_mul_of_pos_left ((test _).mp hy) pv)
  exact (mul_le_mul_of_nonneg_left bound C.le).trans_lt ((by linarith only [lt] : c*(u*max (x-b) 0+v*max (y-b) 0)<u*g x+v*g y).trans_le conc)

theorem layer_crossing {n : ℕ} (s : InformationSource n) (b : ℝ) : OrderedCrossing (layer s) (shift (erlang (n+1)) b) := by
  have q : shift (erlang (n+1)) b=densityMeasure (fun x=>erlangDensity (n+1) (x-b)) := by rw [erlang_density,shift_density (erlangDensity_meas _)]
  haveI : IsProbabilityMeasure (densityMeasure (layerDensity s)) := (layer_eq_density s) ▸ layer_prob s
  haveI : IsProbabilityMeasure (densityMeasure (fun x=>erlangDensity (n+1) (x-b))) := q ▸ inferInstanceAs (IsProbabilityMeasure (shift (erlang (n+1)) b))
  have int {p : ℝ→ℝ} (m : Measurable p) (nn : ∀x,0≤p x) [IsProbabilityMeasure (densityMeasure p)] : Integrable p := by
    simpa using (density_integrable m nn (fun _=>1)).mp (integrable_const (1:ℝ))
  rw [layer_eq_density,q]
  have m : Measurable (fun x : ℝ=>erlangDensity (n+1) (x-b)) := (erlangDensity_meas (n+1)).comp (measurable_id.sub measurable_const)
  exact cdf_crossing (layer_meas s) m (layer_nonneg s) (fun _=>erlangDensity_nonneg _ _)
    (int (layer_meas s) (layer_nonneg s)) (int m (fun _=>erlangDensity_nonneg _ _)) (positive_region_convex s b)

end InformationTransport
end

section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real InformationFluctuations Set

def centered (μ : Measure ℝ) := shift μ (-(∫x,x ∂μ))
def Marginals (jointLaw : Measure (ℝ×ℝ)) (μ ν : Measure ℝ) := jointLaw.map Prod.fst=μ ∧ jointLaw.map Prod.snd=ν
def cost (z : ℝ×ℝ) := (z.2-z.1)^2

/-- Quadratic Wasserstein distance on laws with finite second moments. The
infimum ranges over all finite-cost couplings with the specified marginals. -/
def wassersteinTwo (μ ν : Measure ℝ) : ℝ :=
  sInf {r : ℝ | ∃jointLaw : Measure (ℝ×ℝ),Marginals jointLaw μ ν ∧ Integrable cost jointLaw ∧ r=sqrt (∫z,cost z ∂jointLaw)}

theorem wasserstein_le {μ ν jointLaw} (m : Marginals jointLaw μ ν) (int : Integrable cost jointLaw) :
    wassersteinTwo μ ν≤sqrt (∫z,cost z ∂jointLaw) := by
  unfold wassersteinTwo
  apply csInf_le
  · exact ⟨0,by rintro r ⟨_,_,_,rfl⟩;exact sqrt_nonneg _⟩
  · exact ⟨jointLaw,m,int,rfl⟩

theorem shift_shift (μ : Measure ℝ) (a b : ℝ) : shift (shift μ a) b=shift μ (a+b) := by
  unfold shift;rw [Measure.map_map (by fun_prop) (by fun_prop)];congr 1;funext x;dsimp;ring

theorem cost_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) : Integrable cost (joint μ ν) := by
  have M:=joint_marginals μ ν
  have m : MemLp Prod.fst 2 (joint μ ν) := by
    apply (memLp_map_measure_iff (g:=@id ℝ) measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [M.1]
  have n : MemLp Prod.snd 2 (joint μ ν) := by
    apply (memLp_map_measure_iff (g:=@id ℝ) measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rwa [M.2]
  exact (memLp_two_iff_integrable_sq (n.sub m).aestronglyMeasurable).mp (n.sub m)

theorem center_coupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) (mean : (∫x,x ∂μ)=∫x,x ∂ν) (ord : OrderedCrossing μ ν) :
    ∃jointLaw : Measure (ℝ×ℝ),Marginals jointLaw (centered μ) (centered ν) ∧ Integrable cost jointLaw ∧
      (∫z,cost z ∂jointLaw)≤variance id ν-variance id μ := by
  let a:=∫x,x ∂μ
  let F (z : ℝ×ℝ):=(z.1+(-a),z.2+(-a))
  let jointLaw:=joint μ ν
  have mf : Measurable F := (measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const)
  have marg:=joint_marginals μ ν
  have m (t : (ℝ×ℝ)→ℝ) (mt : Measurable t) (which : ∀z,t (F z)=t z+(-a)) :
      (jointLaw.map F).map t=shift (jointLaw.map t) (-a) := by
    rw [shift,Measure.map_map mt mf,Measure.map_map (g:=fun x : ℝ=>x+(-a)) (measurable_id.add measurable_const) mt]
    congr 1;funext z;exact which z
  have unchanged : cost ∘ F=cost := by funext z;unfold cost F;dsimp;ring
  have mc : Measurable cost := by unfold cost;fun_prop
  refine ⟨jointLaw.map F,⟨?_,?_⟩,?_,?_⟩
  · rw [m _ measurable_fst (fun _=>rfl),show jointLaw.map Prod.fst=μ from marg.1];rfl
  · rw [m _ measurable_snd (fun _=>rfl),show jointLaw.map Prod.snd=ν from marg.2];unfold centered;rw [←mean]
  · apply (integrable_map_measure mc.aestronglyMeasurable mf.aemeasurable).mpr
    rw [unchanged];exact cost_integrable hm hn
  · rw [integral_map mf.aemeasurable mc.aestronglyMeasurable]
    change (∫z,(cost ∘ F) z ∂jointLaw)≤_
    rw [unchanged,variance_eq_sub hn,variance_eq_sub hm]
    have h:=cost_bound μ ν hm hn mean ord
    change (∫z,cost z ∂jointLaw)≤(∫y,y^2 ∂ν)-(∫y,y ∂ν)^2-((∫x,x^2 ∂μ)-(∫x,x ∂μ)^2)
    rw [mean];exact h.trans_eq (by ring)

/-- The centered, exponentially smoothed information is within the square
root of the variance deficit of the centered gamma law in quadratic Wasserstein distance. -/
theorem information_wasserstein {n : ℕ} (s : InformationSource n) :
    wassersteinTwo (centered (layer s)) (centered (gammaMeasure (dim n+1) 1)) ≤
      sqrt (dim n-variance (information s.density) (densityMeasure s.density)) ∧
    ∃jointLaw : Measure (ℝ×ℝ),Marginals jointLaw (centered (layer s)) (centered (gammaMeasure (dim n+1) 1)) ∧
      Integrable cost jointLaw ∧ (∫z,cost z ∂jointLaw)≤dim n-variance (information s.density) (densityMeasure s.density) := by
  let d:=n+1
  let μ:=layer s;let γ:=erlang d
  let b:=(∫x,x ∂μ)-((d:ℝ)+1)
  have stat:=erlang_stats d
  have st:=shift_stats stat.1 b
  have mean : (∫x,x ∂μ)=∫x,x ∂shift γ b := by rw [st.2.1,stat.2.1];dsimp [b];ring
  obtain ⟨jointLaw,M,I,B⟩:=center_coupling (layerLp s) st.1 mean (layer_crossing s b)
  have same : centered (shift γ b)=centered γ := by
    rw [centered,centered,st.2.1,shift_shift];congr 1;ring
  rw [same] at M
  rw [st.2.2,stat.2.2,layer_variance] at B
  have defdim : (d:ℝ)=dim n := by simp [d,dim]
  have law : γ=gammaMeasure (dim n+1) 1 := by change gammaMeasure ((d:ℝ)+1) 1=_;rw [defdim]
  rw [defdim] at B
  have B' : (∫z,cost z ∂jointLaw)≤dim n-variance (information s.density) (densityMeasure s.density) := by linarith
  rw [law] at M
  exact ⟨(wasserstein_le M I).trans (Real.sqrt_le_sqrt B'),jointLaw,M,I,B'⟩

end InformationTransport
end

section
namespace InformationTransport
open scoped NNReal
open MeasureTheory ProbabilityTheory Real Set
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]

theorem integrable_test {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    {X : Ω→ℝ} (mx : Measurable X) : Integrable (fun u=>f (X u)) m := by
  apply (integrable_const (C+|f 0|)).mono' (lip.continuous.measurable.comp mx).aestronglyMeasurable
  filter_upwards with u
  have h:=dist_triangle (f (X u)) (f 0) 0
  have hh:=h.trans (add_le_add (cap (X u) 0) (le_refl (dist (f 0) 0)))
  simpa [Real.dist_eq,Real.norm_eq_abs] using hh

theorem square_first {D : Ω→ℝ} (mD : Measurable D) (cost : Integrable (fun x=>(D x)^2) m) :
    (∫x,|D x| ∂m)≤sqrt (∫x,(D x)^2 ∂m) := by
  have lp : MemLp (fun x=>|D x|) 2 m := (memLp_two_iff_integrable_sq (continuous_abs.measurable.comp mD).aestronglyMeasurable).mpr (by simpa using cost)
  have H:=variance_nonneg (fun x=>|D x|) m
  rw [variance_eq_sub lp] at H
  apply Real.le_sqrt_of_sq_le;simpa using (sub_nonneg.mp H)

theorem integral_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    (a : ℝ) (ha : 0≤a) {X Y : Ω→ℝ} (mx : Measurable X) (my : Measurable Y)
    (cost : Integrable (fun u=>(Y u-X u)^2) m) :
    |(∫u,f (a*X u) ∂m)-(∫u,f (a*Y u) ∂m)|≤L*a*sqrt (∫u,(Y u-X u)^2 ∂m) := by
  let D:=fun u=>Y u-X u
  have md : Measurable D:=my.sub mx
  have lp : MemLp D 2 m := (memLp_two_iff_integrable_sq md.aestronglyMeasurable).mpr cost
  have int : Integrable (fun u=>|D u|) m := (lp.integrable (by norm_num)).abs
  have i1:=integrable_test lip cap (measurable_const.mul mx) (m:=m) (X:=fun u=>a*X u)
  have i2:=integrable_test lip cap (measurable_const.mul my) (m:=m) (X:=fun u=>a*Y u)
  have cmp (u : Ω) : ‖f (a*X u)-f (a*Y u)‖≤(L:ℝ)*a*|D u| := by
    have h:=lip.dist_le_mul (a*X u) (a*Y u)
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg ha,abs_sub_comm (X u) (Y u)] at h
    simpa [D,Real.norm_eq_abs,mul_assoc] using h
  rw [←integral_sub i1 i2,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ((i1.sub i2).norm) (int.const_mul ((L:ℝ)*a)) cmp).trans
  rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (square_first md cost) (mul_nonneg L.coe_nonneg ha)

theorem coupling_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    (a : ℝ) (ha : 0≤a) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {jointLaw : Measure (ℝ×ℝ)}
    (H : Marginals jointLaw μ ν) (int : Integrable cost jointLaw) {b : ℝ} (B : (∫z,cost z ∂jointLaw)≤b) :
    |(∫x,f (a*x) ∂μ)-(∫y,f (a*y) ∂ν)|≤L*a*sqrt b := by
  haveI : IsProbabilityMeasure jointLaw := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (H.1.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  have m : Measurable (fun x : ℝ=>f (a*x)):=lip.continuous.measurable.comp (measurable_const.mul measurable_id)
  rw [←H.1,←H.2,integral_map measurable_fst.aemeasurable m.aestronglyMeasurable,integral_map measurable_snd.aemeasurable m.aestronglyMeasurable]
  exact (integral_gap lip cap a ha measurable_fst measurable_snd int).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt B) (mul_nonneg L.coe_nonneg ha))

end InformationTransport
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
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal
def standardGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
def modeLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨erlang (n+1),inferInstance⟩ : ProbabilityMeasure ℝ) (fun y=>shortStep n*(y-dim n))

def modeFactor (n : ℕ) := rootDim n*exp (-(dim n))*(dim n)^(n+1)/((n+1).factorial:ℝ)
theorem modeFactor_stirling (n : ℕ) : modeFactor n=(sqrt 2*Stirling.stirlingSeq (n+1))⁻¹ := by
  let d:=n+1
  have pos : (0:ℝ)<d:=by dsimp [d];positivity
  have rt : sqrt (2:ℝ)≠0:=by positivity
  have fact : (d.factorial:ℝ)≠0:=by positivity
  have e : exp (d:ℝ)=(exp 1)^d := by simpa using Real.exp_nat_mul 1 d
  have dim_eq : dim n=(d:ℝ) := by simp [dim,d]
  have r : rootDim n=sqrt (d:ℝ) := by simp [rootDim,d]
  change rootDim n*exp (-(dim n))*(dim n)^d/(d.factorial:ℝ)=(sqrt 2*Stirling.stirlingSeq d)⁻¹
  rw [dim_eq,r,Stirling.stirlingSeq,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.exp_neg,e,div_pow]
  field_simp

theorem modeFactor_limit : Tendsto modeFactor atTop (𝓝 ((sqrt (2*Real.pi))⁻¹)) := by
  have h:=Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have e: sqrt (2*Real.pi)=sqrt 2*sqrt Real.pi:=Real.sqrt_mul (by norm_num) _
  change Tendsto (fun n=>modeFactor n) _ _
  simpa [modeFactor_stirling,e,Function.comp_def] using (tendsto_const_nhds.mul h).inv₀ (show sqrt 2*sqrt Real.pi≠0 by positivity)

def modeDensity (n : ℕ) (x : ℝ) := rootDim n*erlangDensity (n+1) (dim n+rootDim n*x)
theorem mode_density (n : ℕ) : (modeLaw n : Measure ℝ)=densityMeasure (modeDensity n) := by
  change (erlang (n+1)).map (fun y : ℝ=>(rootDim n)⁻¹*(y-dim n))=_
  rw [erlang_density,densityMeasure,affine_density_image (dim n) (rootDim_pos n) (erlangDensity_meas _).real_toNNReal.coe_nnreal_ennreal]
  congr 1;funext z;change ENNReal.ofReal _*ENNReal.ofReal _=ENNReal.ofReal _
  rw [←ENNReal.ofReal_mul (rootDim_pos n).le];rfl

theorem mode_formula (n : ℕ) (x : ℝ) : modeDensity n x=modeFactor n*profileWeight n (fun _=>0) x := by
  let r:=rootDim n;let d:=dim n
  have pr : 0<r:=rootDim_pos n
  have pd : 0<d:=by dsimp [d,dim];positivity
  have sq : r^2=d:=rootDim_sq n
  have width : d+r*x=d*(1+r⁻¹*x) := by rw [←sq];field_simp <;> ring
  have dens:=erlang_shift_formula (n+1) (Nat.succ_ne_zero _) 0 (d+r*x)
  simp only [sub_zero,Real.exp_zero,one_div] at dens
  change r*erlangDensity (n+1) (d+r*x)=_
  rw [dens,neg_add,Real.exp_add,show max (d+r*x) 0=d*max (1+r⁻¹*x) 0 by rw [width, mul_max_of_nonneg _ _ pd.le,mul_zero],mul_pow]
  simp only [modeFactor,profileWeight,profileWidth,shortStep,mul_zero,add_zero,←one_div]
  dsimp [r,d];ring

theorem mode_clt : Tendsto modeLaw atTop (𝓝 standardGaussian) := by
  have pdf (z : ℝ) : Tendsto (fun n=>modeDensity n z) atTop (𝓝 (gaussianPDFReal 0 1 z)) := by
    simpa [mode_formula,gaussianPDFReal,neg_div] using modeFactor_limit.mul (profile_weight_limit (fun _=>0) z)
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G op
  have mle (n : ℕ) : Measurable (modeDensity n) := measurable_const.mul ((erlangDensity_meas _).comp (measurable_const.add (measurable_const.mul measurable_id)))
  change gaussianReal 0 1 G≤_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ op.measurableSet]
  have series (n) : (modeLaw n : Measure ℝ) G=∫⁻z in G,ENNReal.ofReal (modeDensity n z) := by
    rw [mode_density,densityMeasure,withDensity_apply _ op.measurableSet];rfl
  simp_rw [series]
  calc
    _=∫⁻z in G,liminf (fun n=>ENNReal.ofReal (modeDensity n z)) atTop := by
      apply lintegral_congr;intro z;exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (pdf z)).liminf_eq).symm
    _≤_ := lintegral_liminf_le (fun n=>(mle n).ennreal_ofReal)

end InformationTransport
end

section
namespace InformationTransport
open scoped NNReal
open MeasureTheory ProbabilityTheory Real InformationFluctuations
theorem layer_mean {n : ℕ} (s : InformationSource n) : (∫x,x ∂layer s)=s.entropy+1 := by
  letI:=s.probability;letI:=exp_prob
  have mi : Measurable (information s.density) := s.measurable.log.neg
  have ms : Measurable (fun z : Space n×ℝ=>information s.density z.1+z.2):=(mi.comp measurable_fst).add measurable_snd
  have expmean : (∫x,x ∂exponentialLaw)=1 := by rw [exponential_erlang,(erlang_stats 0).2.1];norm_num
  rw [layer,integral_map (f:=fun x : ℝ=>x) ms.aemeasurable measurable_id.aestronglyMeasurable]
  rw [integral_add (f:=fun z : Space n×ℝ=>information s.density z.1) (g:=fun z : Space n×ℝ=>z.2) (s.integrable.comp_fst _)
    (exponential_integrable.comp_snd _),integral_fun_fst,integral_fun_snd (fun y : ℝ=>y),expmean];simp [InformationSource.entropy]

def scaledIntegral (f : ℝ→ℝ) (a : ℝ) (μ : Measure ℝ) := ∫x,f (a*x) ∂μ

theorem scaled_centered (f : ℝ→ℝ) (mf : Measurable f) (a : ℝ) (μ : Measure ℝ) :
    scaledIntegral f a (centered μ)=∫x,f (a*(x-(∫y,y ∂μ))) ∂μ := by
  let F:=fun x=>f (a*x)
  have m : Measurable F:=mf.comp (measurable_const.mul measurable_id)
  rw [scaledIntegral,centered,shift,integral_map (f:=F) (by fun_prop) m.aestronglyMeasurable];rfl

theorem information_noise_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    {n : ℕ} (s : InformationSource n) :
    |(∫z,f z ∂(s.law : Measure ℝ))-scaledIntegral f (shortStep n) (centered (layer s))|≤L*shortStep n := by
  letI:=s.probability;letI:=exp_prob
  let P:= (densityMeasure s.density).prod exponentialLaw
  let I:=information s.density
  let X (z : Space n×ℝ):=I z.1-s.entropy
  let Y (z : Space n×ℝ):=I z.1+z.2-(s.entropy+1)
  let a:=shortStep n
  have mi : Measurable I:=s.measurable.log.neg
  have mx : Measurable X:=(mi.comp measurable_fst).sub measurable_const
  have my : Measurable Y:=((mi.comp measurable_fst).add measurable_snd).sub measurable_const
  have d (z) : (Y z-X z)^2=(z.2-1)^2 := by dsimp [X,Y];ring
  have expmean : (∫x,x ∂exponentialLaw)=1 := by rw [exponential_erlang,(erlang_stats 0).2.1];norm_num
  have lp : MemLp id 2 exponentialLaw := exponential_erlang ▸ (erlang_stats 0).1
  have sq : Integrable (fun y : ℝ=>(y-1)^2) exponentialLaw :=
    (memLp_two_iff_integrable_sq (lp.sub (memLp_const 1)).aestronglyMeasurable).mp (lp.sub (memLp_const 1))
  have cost : Integrable (fun z=>(Y z-X z)^2) P := by simp_rw [d];exact sq.comp_snd _
  have val : (∫z,(Y z-X z)^2 ∂P)=1 := by
    simp_rw [d];rw [show P=(densityMeasure s.density).prod exponentialLaw from rfl,integral_fun_snd (fun y : ℝ=>(y-1)^2)]
    have var : variance id exponentialLaw=1 := by rw [exponential_erlang,(erlang_stats 0).2.2];norm_num
    simp only [probReal_univ,one_smul]
    rwa [variance_eq_integral measurable_id.aemeasurable,show (∫x,id x ∂exponentialLaw)=1 from expmean] at var
  have bound:=integral_gap lip cap a (shortStep_pos n).le mx my cost
  rw [val,Real.sqrt_one,mul_one] at bound
  have mF:=lip.continuous.measurable
  have source : (∫z,f z ∂(s.law : Measure ℝ))=∫z,f (a*X z) ∂P := by
    change (∫z,f z ∂(densityMeasure s.density).map s.centered)=_
    have mz : Measurable s.centered := (mi.sub measurable_const).div_const _
    rw [integral_map mz.aemeasurable mF.aestronglyMeasurable]
    rw [show (∫z,f (a*X z) ∂P)=∫x,f (a*(I x-s.entropy)) ∂densityMeasure s.density from by simpa [P,X] using integral_fun_fst (μ:=(densityMeasure s.density)) (ν:=exponentialLaw) (fun x=>f (a*(I x-s.entropy)))]
    congr 1;funext x;congr 1;change (I x-s.entropy)/rootDim n=(rootDim n)⁻¹*(I x-s.entropy);ring
  have smoothed : scaledIntegral f a (centered (layer s))=∫z,f (a*Y z) ∂P := by
    rw [scaled_centered _ mF,layer_mean,layer,integral_map (f:=fun x : ℝ=>f (a*(x-(s.entropy+1)))) (by exact ((mi.comp measurable_fst).add measurable_snd).aemeasurable) (mF.comp (measurable_const.mul (measurable_id.sub measurable_const))).aestronglyMeasurable]
  rw [source,show shortStep n=a from rfl,smoothed];exact bound

theorem gamma_noise_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C) (n : ℕ) :
    |scaledIntegral f (shortStep n) (centered (erlang (n+1)))-(∫z,f z ∂(modeLaw n : Measure ℝ))|≤L*shortStep n := by
  let γ:=erlang (n+1);let d:=dim n
  let X:=fun x : ℝ=>x-(d+1);let Y:=fun x : ℝ=>x-d
  have D (x) : (Y x-X x)^2=1 := by unfold X Y;ring
  have cost : Integrable (fun x=>(Y x-X x)^2) γ := by simp_rw [D];exact integrable_const _
  have B:=integral_gap lip cap _ (shortStep_pos n).le (X:=X) (Y:=Y) (by fun_prop) (by fun_prop) cost
  simp_rw [D] at B;simp only [integral_const,probReal_univ,one_smul,Real.sqrt_one,mul_one] at B
  rw [scaled_centered _ lip.continuous.measurable,(erlang_stats _).2.1]
  change |_-∫z,f z ∂γ.map (fun y=>shortStep n*(y-d))|≤_
  rw [integral_map (by fun_prop) lip.continuous.measurable.aestronglyMeasurable]
  simpa [X,Y,γ,d,dim] using B

end InformationTransport
end

section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real InformationFluctuations Filter
open scoped NNReal Topology

attribute [local instance 2000] sourceFinite sourceBorel

def varianceFraction {n : ℕ} (s : InformationSource n) := variance (information s.density) (densityMeasure s.density)/dim n

theorem endpoint_integral_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    {n : ℕ} (s : InformationSource n) :
    |(∫z,f z ∂(s.law : Measure ℝ))-(∫z,f z ∂(modeLaw n : Measure ℝ))| ≤
      L*(2*shortStep n+sqrt (1-varianceFraction s)) := by
  let μ:=centered (layer s)
  let ν:=centered (erlang (n+1))
  have e : erlang (n+1)=gammaMeasure (dim n+1) 1 := by simp [erlang,dim]
  let a:=shortStep n
  obtain ⟨J,M,I,B⟩:=(information_wasserstein s).2
  rw [←e] at M
  haveI : IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure (shift (layer s) _))
  have middle := coupling_gap (μ:=μ) (ν:=ν) lip cap a (shortStep_pos n).le M I B
  change |scaledIntegral f a μ-scaledIntegral f a ν|≤_ at middle
  let E:=(∫z,f z ∂(s.law : Measure ℝ));let G:=(∫z,f z ∂(modeLaw n : Measure ℝ))
  have first : |E-scaledIntegral f a μ|≤L*a:=information_noise_gap lip cap s
  have last : |scaledIntegral f a ν-G|≤L*a:=gamma_noise_gap lip cap n
  have root : a*sqrt (dim n-variance (information s.density) (densityMeasure s.density))=sqrt (1-varianceFraction s) := by
    have dp : 0<dim n:=by unfold dim;positivity
    rw [varianceFraction,show 1-variance (information s.density) (densityMeasure s.density)/dim n=
        (dim n-variance (information s.density) (densityMeasure s.density))/dim n by field_simp,
      Real.sqrt_div' _ dp.le]
    change (sqrt (dim n))⁻¹*_= _/sqrt (dim n);ring
  change |E-G|≤_
  calc
    _=|(E-scaledIntegral f a μ)+((scaledIntegral f a μ-scaledIntegral f a ν)+(scaledIntegral f a ν-G))| := by congr 1;ring
    _≤|E-scaledIntegral f a μ|+(|scaledIntegral f a μ-scaledIntegral f a ν|+|scaledIntegral f a ν-G|) :=
      (abs_add_le ..).trans (add_le_add (le_refl _) (abs_add_le ..))
    _≤(L:ℝ)*a+((L:ℝ)*a*sqrt (dim n-variance (information s.density) (densityMeasure s.density))+(L:ℝ)*a) :=
      add_le_add first (add_le_add middle last)
    _=_ := by rw [mul_assoc,root];change _=L*(2*a+_);ring

/-- The central limit theorem at maximal variance fraction for arbitrary
sequences of log-concave densities in unbounded Euclidean dimensions. -/
theorem extremal_variance_clt {d : ℕ→ℕ} (s : ∀k,InformationSource (d k))
    (grow : Tendsto d atTop atTop) (extreme : Tendsto (fun k=>varianceFraction (s k)) atTop (𝓝 1)) :
    Tendsto (fun k=>(s k).law) atTop (𝓝 standardGaussian) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,cap⟩ ⟨L,lip⟩
  have g:=tendsto_iff_forall_lipschitz_integral_tendsto.mp (mode_clt.comp grow) f ⟨C,cap⟩ ⟨L,lip⟩
  let E (k):=∫z,f z ∂((s k).law : Measure ℝ)
  let G (k):=∫z,f z ∂(modeLaw (d k) : Measure ℝ)
  have vanish : Tendsto (fun k=>sqrt (1-varianceFraction (s k))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=1)).sub extreme)
  have speed : Tendsto (fun k=>(L:ℝ)*(2*shortStep (d k)+sqrt (1-varianceFraction (s k)))) atTop (𝓝 0) := by
    simpa using (((shortStep_limit.comp grow).const_mul 2).add vanish).const_mul (L:ℝ)
  have diff : Tendsto (fun k=>E k-G k) atTop (𝓝 0) := squeeze_zero_norm
    (fun k=>by simpa [E,G,Real.norm_eq_abs] using endpoint_integral_gap lip cap (s k)) speed
  simpa [E,G,Function.comp_def] using diff.add g

def standardizedLaw {n : ℕ} (s : InformationSource n) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨densityMeasure s.density,s.probability⟩ : ProbabilityMeasure (Space n)) (standardized s.density)

private theorem scaled_product (a : ℝ) (μ : ProbabilityMeasure ℝ) :
    ((diracProba a).prod μ).map (fun z : ℝ×ℝ=>z.1*z.2)=μ.map (a*·) := by
  apply Subtype.ext
  change ((Measure.dirac a).prod (μ : Measure ℝ)).map _=(μ : Measure ℝ).map _
  rw [Measure.dirac_prod,Measure.map_map (g:=fun z : ℝ×ℝ=>z.1*z.2) (measurable_fst.mul measurable_snd) measurable_prodMk_left]
  rfl

theorem scale_standardized {n : ℕ} (s : InformationSource n) :
    s.law.map ((sqrt (varianceFraction s))⁻¹*·)=standardizedLaw s := by
  apply Subtype.ext
  change ((densityMeasure s.density).map s.centered).map ((sqrt (varianceFraction s))⁻¹*·)=(densityMeasure s.density).map (standardized s.density)
  have mz : Measurable s.centered := (s.measurable.log.neg.sub measurable_const).div_const _
  rw [Measure.map_map (g:=fun x : ℝ=>(sqrt (varianceFraction s))⁻¹*x) (measurable_const.mul measurable_id) mz]
  congr 1;funext x
  have dp : 0<dim n:=by unfold dim;positivity
  simp only [Function.comp_apply,varianceFraction,Real.sqrt_div' _ dp.le,inv_div,InformationSource.centered,standardized]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr dp)]

/-- The Gaussian limit also holds with the actual standard deviation as denominator. -/
theorem standardized_extremal_clt {d : ℕ→ℕ} (s : ∀k,InformationSource (d k))
    (grow : Tendsto d atTop atTop) (extreme : Tendsto (fun k=>varianceFraction (s k)) atTop (𝓝 1)) :
    Tendsto (fun k=>standardizedLaw (s k)) atTop (𝓝 standardGaussian) := by
  let a (k : ℕ):=(sqrt (varianceFraction (s k)))⁻¹
  have ar : Tendsto a atTop (𝓝 1) := by
    have r : Tendsto (fun k=>sqrt (varianceFraction (s k))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp extreme
    simpa [a] using r.inv₀ (by norm_num)
  have h:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ar).prodMk_nhds (extremal_variance_clt s grow extreme))
  have g:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_fst.mul continuous_snd)
  change Tendsto (fun k=>((diracProba (a k)).prod (s k).law).map (fun z : ℝ×ℝ=>z.1*z.2)) atTop
    (𝓝 (((diracProba (1:ℝ)).prod standardGaussian).map (fun z : ℝ×ℝ=>z.1*z.2))) at g
  have ident : standardGaussian.map (fun x : ℝ=>x)=standardGaussian := by
    apply Subtype.ext;exact Measure.map_id
  simpa only [scaled_product,a,scale_standardized,one_mul,ident] using g

end InformationTransport
end
