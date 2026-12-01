module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Convex.Continuous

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
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
variable {n : ℕ}

theorem weighted_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {g : α→β} (hg : Measurable g) {f : β→ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext1 s hs; rw [Measure.map_apply hg hs,withDensity_apply _ (hg hs),withDensity_apply _ hs,setLIntegral_map hs hf hg]
  rfl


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


end IsotropicRadius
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


end InformationTransport
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def trunc : Set ℝ := Icc (-1) 1
def amp (m : ℕ) := (16*sqrt m)⁻¹
def stepLog (m : ℕ) (z : ℝ) := log (1+amp m*z)
def energy (m j : ℕ) (z : ℝ) := z^2/2+j*stepLog m z

theorem amp_pos {m : ℕ} (hm : 0<m) : 0<amp m := by unfold amp; positivity

theorem amp_le {m : ℕ} (hm : 0<m) : amp m ≤ 1/16 := by
  have h : (1:ℝ)≤sqrt m := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hm
  unfold amp
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num;linarith

theorem width_pos {m : ℕ} (hm : 0<m) {z : ℝ} (hz : z∈trunc) : 0<1+amp m*z := by
  have h := mul_le_mul_of_nonneg_left hz.1 (amp_pos hm).le
  nlinarith [amp_le hm]

theorem log_approx {x : ℝ} (h : |x|≤1/2) : |log (1+x)-x|≤2*x^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have p : 0<1+x := by linarith
  have U := Real.log_le_sub_one_of_pos p
  have L := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at L
  have B : -log (1+x)*(1+x)≤ -x := by
    have H := mul_le_mul_of_nonneg_right L p.le
    rw [sub_mul,inv_mul_cancel₀ p.ne',one_mul] at H;linarith
  apply abs_le.mpr;constructor
  · by_contra! bad
    have cc := mul_lt_mul_of_pos_right bad p
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0≤1+2*x)]
  · nlinarith [sq_nonneg x]

theorem log_bound {m : ℕ} (hm : 0<m) {z : ℝ} (hz : z∈trunc) :
    |stepLog m z| ≤ 2*amp m := by
  have az := abs_le.mpr hz
  have ha := amp_pos hm
  have c : |amp m*z|≤amp m := by rw [abs_mul,abs_of_pos ha];nlinarith [mul_le_mul_of_nonneg_left (show |z|≤1 from az) ha.le]
  have b := log_approx (x:=amp m*z) (c.trans (by linarith [amp_le hm]))
  have d := sq_le_sq₀ (abs_nonneg _) ha.le |>.mpr c
  rw [sq_abs] at d
  change |log (1+amp m*z)|≤_
  have t := abs_sub_le (log (1+amp m*z)) (amp m*z) 0
  simp only [sub_zero] at t
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (amp_le hm))]

theorem energy_convex {m j : ℕ} (hm : 0<m) (hj : j≤m) :
    ConvexOn ℝ trunc (energy m j) := by
  let a := amp m
  let D (z : ℝ) := z + j*(a/(1+a*z))
  have dz {z : ℝ} (hz : z∈trunc) : HasDerivAt (energy m j) (D z) z := by
    have p : 1+a*z≠0 := (width_pos hm hz).ne'
    have h := ((((hasDerivAt_id z).pow 2).div_const 2).add
      (((((hasDerivAt_id z).const_mul a).const_add 1).log p).const_mul (j:ℝ)))
    convert h using 1 <;> (try funext x) <;> dsimp [energy,stepLog,D,a] <;> ring
  have dd {z : ℝ} (hz : z∈trunc) : HasDerivAt D (1-j*a^2/(1+a*z)^2) z := by
    have p : 1+a*z≠0 := (width_pos hm hz).ne'
    have h := (hasDerivAt_id z).add (((((hasDerivAt_id z).const_mul a).const_add 1).inv p).const_mul ((j:ℝ)*a))
    convert h using 1 <;> (try funext x) <;> dsimp [D] <;> ring
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (fun z hz => (dz hz).continuousAt.continuousWithinAt)
  · intro z hz;exact (dz (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have mem : z∈trunc := interior_subset hz
    have eq : deriv (energy m j) =ᶠ[𝓝 z] D :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hz) (fun x h => (dz (interior_subset h)).deriv)
    exact (eq.hasDerivAt_iff.mpr (dd mem)).differentiableAt.differentiableWithinAt
  · intro z hz
    have mem : z∈trunc := interior_subset hz
    have eq : deriv (energy m j) =ᶠ[𝓝 z] D :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hz) (fun x h => (dz (interior_subset h)).deriv)
    rw [Function.iterate_succ_apply',Function.iterate_one,(eq.hasDerivAt_iff.mpr (dd mem)).deriv]
    have W := width_pos hm mem
    have small := amp_le hm
    have A : (m:ℝ)*a^2=1/256 := by dsimp [a,amp]; field_simp; nlinarith [Real.sq_sqrt (x:=(m:ℝ)) (by positivity)]
    have J := mul_le_mul_of_nonneg_right (show (j:ℝ)≤m by exact_mod_cast hj) (sq_nonneg a)
    have lower := mul_le_mul_of_nonneg_left mem.1 (amp_pos hm).le
    change 0≤1-j*(amp m)^2/(1+amp m*z)^2
    rw [sub_nonneg,div_le_iff₀ (sq_pos_of_pos W),one_mul]
    dsimp [a] at *
    nlinarith [sq_nonneg (amp m*z), mem.1]

end ProcessInformation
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


end InformationFluctuations
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def latentWeight (x : ℝ) := trunc.indicator (fun z : ℝ => exp (-(z^2/2))) x
def latent := densityMeasure (normalizedDensity latentWeight)

theorem weight_meas : Measurable latentWeight := (by fun_prop : Measurable (fun z : ℝ => exp (-(z^2/2)))).indicator measurableSet_Icc
theorem weight_nonneg (x : ℝ) : 0≤latentWeight x := indicator_nonneg (fun _ _ => (exp_pos _).le) x
theorem weight_integrable : Integrable latentWeight := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact (by fun_prop : Continuous (fun z : ℝ => exp (-(z^2/2)))).continuousOn.integrableOn_compact isCompact_Icc

theorem weight_pos : 0<massOf latentWeight := by
  rw [massOf,integral_pos_iff_support_of_nonneg weight_nonneg weight_integrable]
  have support : Function.support latentWeight = trunc := by
    ext z;by_cases h:z∈trunc <;> simp [latentWeight,Function.mem_support,h]
  rw [support,trunc,Real.volume_Icc];norm_num

instance : IsProbabilityMeasure latent := normalized_probability weight_meas weight_nonneg weight_pos
instance : NullSingletonClass latent := by dsimp [latent,densityMeasure]; infer_instance

theorem latent_support : ∀ᵐz ∂latent,z∈trunc := by
  unfold latent densityMeasure
  apply (ae_withDensity_iff (f:=fun x => ((normalizedDensity latentWeight x).toNNReal:ℝ≥0∞)) ((weight_meas.div_const _).real_toNNReal.coe_nnreal_ennreal)).mpr
  filter_upwards with x hx
  by_contra h;simp [normalizedDensity,latentWeight,h] at hx

theorem latent_lp : MemLp id 2 latent := MemLp.of_bound measurable_id.aestronglyMeasurable 1
  (latent_support.mono fun z hz => by simpa [Real.norm_eq_abs] using (abs_le.mpr hz : |z|≤1))

def latentVariance := variance id latent
theorem latentVariance_pos : 0<latentVariance := by
  apply lt_of_le_of_ne (variance_nonneg ..)
  intro h
  have ae := ae_eq_integral_of_variance_eq_zero latent_lp h.symm
  have ne := latent.ae_ne (∫z,id z ∂latent)
  obtain ⟨z,hz,hn⟩ := (ae.and ne).exists
  exact hn hz

theorem latentVariance_le : latentVariance≤1 := by
  rw [latentVariance,variance_eq_sub latent_lp]
  have b : (∫z,(id z)^2 ∂latent)≤1 := by
    calc
      _ ≤ ∫ _ : ℝ,(1:ℝ) ∂latent := by
        apply integral_mono_ae latent_lp.integrable_sq (integrable_const _)
        filter_upwards [latent_support] with z hz
        dsimp;have H := sq_le_sq₀ (abs_nonneg z) (by norm_num : (0:ℝ)≤1) |>.mpr (abs_le.mpr hz)
        simpa using H
      _=1 := by simp
  change (∫z,(id z)^2 ∂latent)-(∫z,id z ∂latent)^2≤1
  linarith [sq_nonneg (∫z,id z ∂latent)]

def slope (m j : ℕ) := j*amp m
theorem amp_sq {m : ℕ} (hm : 0<m) : (m:ℝ)*(amp m)^2=1/256 := by
  unfold amp;field_simp; nlinarith [Real.sq_sqrt (show 0≤(m:ℝ) by positivity)]

theorem energy_approx {m j : ℕ} (hm : 0<m) (hj : j≤m) {z : ℝ} (hz : z∈trunc) :
    |energy m j z-slope m j*z|≤1 := by
  have hp := amp_pos hm
  have c : |amp m*z|≤amp m := by
    rw [abs_mul,abs_of_pos hp];simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hz : |z|≤1) hp.le
  have L := log_approx (x:=amp m*z) (c.trans (by linarith [amp_le hm]))
  have Q := (sq_le_sq₀ (abs_nonneg _) hp.le).mpr c
  rw [sq_abs] at Q
  have J := mul_le_mul_of_nonneg_left L (show (0:ℝ)≤j by positivity)
  have hsq := (sq_le_sq₀ (abs_nonneg z) (by norm_num : (0:ℝ)≤1)).mpr (abs_le.mpr hz)
  rw [sq_abs] at hsq
  have M := mul_le_mul_of_nonneg_right (show (j:ℝ)≤m by exact_mod_cast hj) (sq_nonneg (amp m))
  have Q' := mul_le_mul_of_nonneg_left Q (show (0:ℝ)≤j by positivity)
  rw [amp_sq hm] at M
  have eq : energy m j z-slope m j*z=z^2/2+j*(log (1+amp m*z)-amp m*z) := by unfold energy stepLog slope;ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (show (0:ℝ)≤j by positivity)]
  norm_num;nlinarith

theorem energy_meas (m j : ℕ) : Measurable (energy m j) := by unfold energy stepLog;fun_prop
theorem slope_nonneg {m : ℕ} (hm : 0<m) (j) : 0≤slope m j := mul_nonneg (Nat.cast_nonneg _) (amp_pos hm).le

theorem energy_bound {m j : ℕ} (hm : 0<m) (hj : j≤m) {z : ℝ} (hz : z∈trunc) : |energy m j z|≤1+slope m j := by
  have h := abs_sub_le (energy m j z) (slope m j*z) 0
  simp only [sub_zero,abs_mul,abs_of_nonneg (slope_nonneg hm j)] at h
  have H := mul_le_mul_of_nonneg_left (abs_le.mpr hz : |z|≤1) (slope_nonneg hm j)
  linarith [energy_approx hm hj hz]

theorem energy_lp {m j : ℕ} (hm : 0<m) (hj : j≤m) : MemLp (energy m j) 2 latent :=
  MemLp.of_bound (energy_meas ..).aestronglyMeasurable _ (latent_support.mono fun z hz => energy_bound hm hj hz)

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

private theorem lint_density {α : Type*} [MeasureSpace α] {p : α→ℝ} (mp : Measurable p)
    {f : α→ℝ≥0∞} (mf : Measurable f) :
    (∫⁻x,f x ∂densityMeasure p)=∫⁻x,ENNReal.ofReal (p x)*f x := by
  exact lintegral_withDensity_eq_lintegral_mul _ mp.ennreal_ofReal mf

/-- The density after an independent draw is transformed using the already observed prefix. -/
theorem extend_density {α β γ : Type*} [MeasureSpace α] [MeasureSpace γ] [SFinite (volume:Measure γ)] [SFinite (volume:Measure α)]
    [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] {p : α→ℝ}
    (mp : Measurable p) (nn : ∀x,0≤p x) [IsProbabilityMeasure (densityMeasure p)]
    {T : α×β→γ} (mt : Measurable T) {q : α×γ→ℝ} (mq : Measurable q)
    (fiber : ∀ x,ν.map (fun u => T (x,u)) = densityMeasure (fun t => q (x,t))) :
    ((densityMeasure p).prod ν).map (fun a => (a.1,T a)) =
      densityMeasure (fun a : α×γ => p a.1*q a) := by
  apply Measure.ext_of_lintegral
  intro f mf
  have mcomp := mf.comp (measurable_fst.prodMk mt)
  rw [lintegral_map mf (measurable_fst.prodMk mt),lintegral_prod (f:=fun x => f (x.1,T x)) mcomp.aemeasurable]
  have fmeas : Measurable (fun x => ∫⁻u,f (x,T (x,u)) ∂ν) := Measurable.lintegral_prod_right (f:=fun x u => f (x,T (x,u))) mcomp
  rw [lint_density mp fmeas,lint_density (p:=fun a : α×γ => p a.1*q a) ((mp.comp measurable_fst).mul mq) mf]
  change _=∫⁻ x,ENNReal.ofReal (p x.1*q x)*f x ∂(volume:Measure α).prod volume
  rw [lintegral_prod _ (by fun_prop)]
  apply lintegral_congr;intro x
  have mt' : Measurable (fun u => T (x,u)) := mt.comp (measurable_const.prodMk measurable_id)
  have mf' : Measurable (fun t : γ => f (x,t)) := mf.comp (measurable_const.prodMk measurable_id)
  have mq' : Measurable (fun t : γ => q (x,t)) := mq.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_map mf' mt',fiber x,lint_density mq' mf',←lintegral_const_mul (f:=fun y=>ENNReal.ofReal (q (x,y))*f (x,y)) _ (mq'.ennreal_ofReal.mul mf')]
  simp_rw [ENNReal.ofReal_mul (nn x),mul_assoc]

def unitPdf : ℝ→ℝ := (Icc (0:ℝ) 1).indicator (fun _=>1)
def unitLaw := densityMeasure unitPdf
theorem unit_meas : Measurable unitPdf := measurable_const.indicator measurableSet_Icc
theorem unit_nn (u : ℝ) : 0≤unitPdf u := indicator_nonneg (fun _ _ => by norm_num) _
theorem unit_restrict : unitLaw=(volume : Measure ℝ).restrict (Icc 0 1) := by
  unfold unitLaw densityMeasure unitPdf
  convert (withDensity_indicator (μ:=volume) (f:=fun _ : ℝ => (1:ℝ≥0∞)) (s:=Icc (0:ℝ) 1) measurableSet_Icc) using 1
  · congr 1;funext u;by_cases h:u∈Icc (0:ℝ) 1 <;> simp [h]
  · simp
instance : IsProbabilityMeasure unitLaw := by
  refine ⟨?_⟩;simp [unit_restrict,Real.volume_Icc]

def safeWidth (m : ℕ) (z : ℝ) := max (1/2) (1+amp m*z)
theorem width_eq {m:ℕ} (hm:0<m) {z:ℝ} (hz:z∈trunc) : safeWidth m z=1+amp m*z := by
  apply max_eq_right;have h := mul_le_mul_of_nonneg_left hz.1 (amp_pos hm).le
  linarith [amp_le hm]
theorem safe_pos (m : ℕ) (z : ℝ) : 0<safeWidth m z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
def uniformPdf (s u : ℝ) := (Icc 0 s).indicator (fun _=>s⁻¹) u
theorem uniform_scale {s : ℝ} (hs : 0<s) :
    unitLaw.map (fun u=>s*u) = densityMeasure (uniformPdf s) := by
  have H := affine_density_image (c:=0) (r:=s⁻¹) (inv_pos.mpr hs) unit_meas.real_toNNReal.coe_nnreal_ennreal
  simpa only [unitLaw,densityMeasure,inv_inv,sub_zero,zero_add] using H.trans (by
    congr 1;funext x
    by_cases hx : x∈Icc 0 s
    · have h : s⁻¹*x∈Icc (0:ℝ) 1 := ⟨mul_nonneg (inv_pos.mpr hs).le hx.1,by
        rw [←div_eq_inv_mul,div_le_one hs];exact hx.2⟩
      simp [uniformPdf,unitPdf,hx,h,ENNReal.ofReal]
    · have h : s⁻¹*x∉Icc (0:ℝ) 1 := by
        intro ht;apply hx
        refine ⟨nonneg_of_mul_nonneg_right ht.1 (inv_pos.mpr hs),?_⟩
        simpa [←div_eq_inv_mul,div_le_one hs] using ht.2
      simp [uniformPdf,unitPdf,h,hx])

def expPdf : ℝ→ℝ := (Ioi (0:ℝ)).indicator (fun z=>exp (-z))
def expLaw := InformationTransport.erlang 0
instance : IsProbabilityMeasure expLaw := inferInstanceAs (IsProbabilityMeasure (InformationTransport.erlang 0))
theorem exp_density : expLaw=densityMeasure expPdf := by
  rw [expLaw,InformationTransport.erlang_density];congr 1;funext x;simp [expPdf,InformationTransport.erlangDensity]
theorem exp_meas : Measurable expPdf := (by fun_prop : Measurable (fun z : ℝ=>exp (-z))).indicator measurableSet_Ioi
theorem exp_stats : MemLp id 2 expLaw ∧ (∫z,z ∂expLaw)=1 ∧ variance id expLaw=1 := by simpa [expLaw] using InformationTransport.erlang_stats 0
theorem exp_support : ∀ᵐz ∂expLaw,0<z := by
  rw [exp_density];apply (ae_withDensity_iff (f:=fun x=>ENNReal.ofReal (expPdf x)) exp_meas.ennreal_ofReal).mpr
  filter_upwards with z h;by_contra hz;simp [expPdf,hz] at h

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal
variable {ι : Type*} [Fintype ι]

theorem dens_prod {A B : Type*} [MeasureSpace A] [MeasureSpace B]
    [SFinite (volume:Measure A)] [SFinite (volume:Measure B)] {f:A→ℝ} {g:B→ℝ}
    (mf:Measurable f) (mg:Measurable g) (nf : ∀x,0≤f x) :
    (densityMeasure f).prod (densityMeasure g)=densityMeasure (fun x : A×B => f x.1*g x.2) := by
  unfold densityMeasure; rw [prod_withDensity mf.real_toNNReal.coe_nnreal_ennreal mg.real_toNNReal.coe_nnreal_ennreal]
  congr 1;funext x;exact (ENNReal.ofReal_mul (nf _)).symm

theorem dens_pi {A : ι→Type*} [∀i,MeasureSpace (A i)] [∀i,SigmaFinite (volume:Measure (A i))]
    (f : ∀i,A i→ℝ) (mf:∀i,Measurable (f i)) (nn:∀i x,0≤f i x)
    (int : ∀i,Integrable (f i)) [∀i,IsProbabilityMeasure (densityMeasure (f i))] :
    Measure.pi (fun i=>densityMeasure (f i))=densityMeasure (fun x : ∀i,A i => ∏i,f i (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  change (volume.withDensity _ _) = _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x in Set.univ.pi s,ENNReal.ofReal (∏i,f i (x i)))=_
  change (∫⁻ x, ENNReal.ofReal (∏i,f i (x i)) ∂(Measure.pi fun i => (volume:Measure (A i))).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi,←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep (fun i=>(int i).restrict (s:=s i)))
    (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => nn i (x i))),integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (nn i))]
  apply Finset.prod_congr rfl;intro i _
  rw [densityMeasure,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal ((int i).restrict (s:=s i)) (ae_of_all _ (nn i))

theorem dens_integrable {A : Type*} [MeasureSpace A] {f : A→ℝ} (mf : Measurable f) (nf : ∀x,0≤f x)
    [IsProbabilityMeasure (densityMeasure f)] : Integrable f := by
  simpa using (density_integrable (ρ:=f) mf nf (fun _=>1)).mp (integrable_const 1)

theorem fintype_law {A B : ι→Type*} [∀i,MeasurableSpace (A i)] [∀i,MeasurableSpace (B i)]
    (μ : ∀i, Measure (A i)) [∀i,IsProbabilityMeasure (μ i)]
    (ν : ∀i, Measure (B i)) [∀i,IsProbabilityMeasure (ν i)]
    (g : ∀i,A i→B i) (h : ∀i,MeasurePreserving (g i) (μ i) (ν i)) :
    MeasurePreserving (fun x i=>g i (x i)) (Measure.pi μ) (Measure.pi ν) := measurePreserving_pi μ ν h

def finRange (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun i := ⟨i,Finset.mem_range.mpr i.isLt⟩
  invFun i := ⟨i,Finset.mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fin_coords {A : Type*} [MeasurableSpace A] (μ : ℕ→Measure A) [∀i,IsProbabilityMeasure (μ i)] (n : ℕ) :
    MeasurePreserving (fun x : ℕ→A => fun i : Fin n=>x i) (Measure.infinitePi μ) (Measure.pi fun i:Fin n=>μ i) := by
  classical
  let e := finRange n
  let T := fun x : ↥(Finset.range n)→A => fun i : Fin n => x (e i)
  have h : MeasurePreserving T (Measure.pi fun i : ↥(Finset.range n)=>μ i) (Measure.pi fun i : Fin n=>μ i) := by
    exact measurePreserving_piCongrLeft (fun i : Fin n=>μ i) e.symm
  have g : MeasurePreserving (Finset.range n).restrict (Measure.infinitePi μ) (Measure.pi fun i : ↥(Finset.range n)=>μ i) :=
    ⟨measurable_restrict _,Measure.infinitePi_map_restrict μ⟩
  exact h.comp g

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

def quota (m j : ℕ) := (j:ℝ)/2-latentVariance*(slope m j)^2
def count (m j : ℕ) := ⌊quota m j⌋₊
def active (m i : ℕ) : Prop := count m i < count m (i+1)
instance (m i : ℕ) : Decidable (active m i) := inferInstanceAs (Decidable (_<_))

theorem quota_zero (m : ℕ) : quota m 0=0 := by simp [quota,slope]
theorem count_zero (m : ℕ) : count m 0=0 := by simp [count,quota_zero]
theorem quota_step {m i : ℕ} (hi : i<m) :
    quota m i ≤ quota m (i+1) ∧ quota m (i+1) ≤ quota m i + 1 := by
  have hm : 0<m := by omega
  have v := latentVariance_pos
  have hA := amp_sq hm
  have A := sq_nonneg (amp m)
  have eq : quota m (i+1)-quota m i = 1/2-latentVariance*((2*(i:ℝ)+1)*amp m^2) := by
    unfold quota slope;push_cast;ring
  have le : 2*(i:ℝ)+1 ≤ 2*m := by exact_mod_cast (show 2*i+1≤2*m by omega)
  have z := mul_le_mul_of_nonneg_right le A
  have small := mul_le_mul_of_nonneg_right latentVariance_le (show 0≤(2*(i:ℝ)+1)*amp m^2 by positivity)
  have nn := mul_nonneg v.le (show 0≤(2*(i:ℝ)+1)*amp m^2 by positivity)
  constructor <;> nlinarith

theorem quota_nonneg {m j : ℕ} (hj : j≤m) : 0≤quota m j := by
  induction j with
  | zero => simp [quota_zero]
  | succ j ih => exact (ih (by omega)).trans (quota_step (by omega : j<m)).1

theorem count_step {m i : ℕ} (hi : i<m) : count m (i+1)=count m i + if active m i then 1 else 0 := by
  have l := Nat.floor_mono (quota_step hi).1
  have u := Nat.floor_mono (quota_step hi).2
  rw [Nat.floor_add_one (quota_nonneg hi.le)] at u
  change count m i≤count m (i+1) at l
  change count m (i+1)≤count m i+1 at u
  by_cases h : active m i <;> simp only [h,if_true,if_false,add_zero] <;> unfold active at h <;> omega

theorem count_eq_sum {m j : ℕ} (hj : j≤m) :
    (∑i∈Finset.range j, if active m i then 1 else 0)=count m j := by
  induction j with
  | zero => simp [count_zero]
  | succ j ih => rw [Finset.sum_range_succ,ih (by omega),count_step (by omega : j<m)]

theorem quota_error {m j : ℕ} (hj : j≤m) : |(count m j:ℝ)-quota m j|≤1 := by
  have L := Nat.floor_le (quota_nonneg hj)
  have U := Nat.lt_floor_add_one (quota m j)
  change |(⌊quota m j⌋₊:ℝ)-quota m j|≤1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Each new block is much longer than the combined lengths of all preceding blocks. -/
def start : ℕ→ℕ
  | 0 => 0
  | k+1 => start k + 1+2*(start k+1)^4
def blockSize (k : ℕ) := (start k+1)^4
theorem start_succ (k : ℕ) : start (k+1)=start k+1+2*blockSize k := rfl
theorem size_pos (k : ℕ) : 0<blockSize k := Nat.pow_pos (by omega)
theorem start_incr : StrictMono start := strictMono_nat_of_lt_succ fun k => by rw [start_succ];omega
theorem start_unbounded : Tendsto start atTop atTop := start_incr.tendsto_atTop
theorem start_ge (k : ℕ) : k≤start k := start_incr.id_le k
theorem prev_negligible : Tendsto (fun k => (start k:ℝ)/blockSize k) atTop (𝓝 0) := by
  have h : Tendsto (fun k => (1:ℝ)/((start k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp start_unbounded
  apply squeeze_zero (fun _ => by positivity) _ h
  intro k;unfold blockSize;push_cast
  have p : 0<(start k:ℝ)+1 := by positivity
  rw [div_le_div_iff₀ (pow_pos p _) p]
  nlinarith [sq_nonneg ((start k:ℝ)+1),pow_nonneg (Nat.cast_nonneg (start k) : 0≤(start k:ℝ)) 3,
    pow_nonneg (Nat.cast_nonneg (start k) : 0≤(start k:ℝ)) 4]

theorem covers (n : ℕ) : ∃k, start k≤n ∧ n<start (k+1) := by
  let k := n+1
  have hk : n<start k := lt_of_lt_of_le (Nat.lt_succ_self n) (start_ge k)
  let t := Nat.find (show ∃ k,n<start k from ⟨k,hk⟩)
  have h : n<start t := Nat.find_spec (show ∃ k,n<start k from ⟨k,hk⟩)
  cases ht : t with
  | zero => simp [ht,start] at h
  | succ j =>
    refine ⟨j,?_,ht ▸ h⟩
    have := Nat.find_min (show ∃ k,n<start k from ⟨k,hk⟩) (show j<t by omega)
    omega

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def noiseLaw (m i : ℕ) : Measure ℝ := if active m i then expLaw else unitLaw
instance (m i : ℕ) : IsProbabilityMeasure (noiseLaw m i) := by unfold noiseLaw;split <;> infer_instance
def noisePdf (m i : ℕ) : ℝ→ℝ := if active m i then expPdf else unitPdf
theorem noise_meas (m i : ℕ) : Measurable (noisePdf m i) := by unfold noisePdf;split <;> first | exact exp_meas | exact unit_meas
theorem noise_nn (m i : ℕ) (x : ℝ) : 0≤noisePdf m i x := by
  unfold noisePdf;split
  · exact indicator_nonneg (fun _ _=>(exp_pos _).le) x
  · exact unit_nn x
theorem noise_density (m i : ℕ) : noiseLaw m i=densityMeasure (noisePdf m i) := by
  by_cases h:active m i <;> simp [h,noiseLaw,noisePdf,exp_density,unitLaw]

abbrev Row (j l : ℕ) := (ℝ × (Fin j→ℝ)) × (Fin l→ℝ)
abbrev Seeds := (ℝ × (ℕ→ℝ)) × (ℕ→ℝ)
def seeds (m : ℕ) : Measure Seeds :=
  (latent.prod (Measure.infinitePi (fun _ : ℕ=>unitLaw))).prod (Measure.infinitePi (noiseLaw m))
instance (m : ℕ) : IsProbabilityMeasure (seeds m) := by unfold seeds;infer_instance

def draw (m j l : ℕ) (o : Seeds) : Row j l :=
  ((o.1.1,fun i=>safeWidth m o.1.1*o.1.2 i),fun i=>o.2 i)
theorem draw_meas (m j l : ℕ) : Measurable (draw m j l) := by unfold draw safeWidth;fun_prop

def rowLaw (m j l : ℕ) := (seeds m).map (draw m j l)
instance (m j l : ℕ) : IsProbabilityMeasure (rowLaw m j l) :=
  (Measure.isProbabilityMeasure_map_iff (draw_meas m j l).aemeasurable).mpr inferInstance

def trim {m j l : ℕ} (hj : j≤m) (hl : l≤m) (r : Row m m) : Row j l :=
  ((r.1.1,fun i=>r.1.2 (Fin.castLE hj i)),fun i=>r.2 (Fin.castLE hl i))
theorem trim_preserves {m j l : ℕ} (hj : j≤m) (hl : l≤m) :
    MeasurePreserving (trim hj hl) (rowLaw m m m) (rowLaw m j l) := by
  have h : Measurable (trim hj hl) := by unfold trim;fun_prop
  exact ⟨h,by rw [rowLaw,Measure.map_map h (draw_meas ..)];rfl⟩

def rawPdf (m j : ℕ) (p : ℝ×(Fin j→ℝ)) :=
  normalizedDensity latentWeight p.1 * ∏i:Fin j,uniformPdf (safeWidth m p.1) (p.2 i)
def rowPdf (m j l : ℕ) (p : Row j l) := rawPdf m j p.1 * ∏i:Fin l,noisePdf m i (p.2 i)

theorem uniform_meas : Measurable (fun x : ℝ×ℝ=>uniformPdf x.1 x.2) := by
  let S : Set (ℝ×ℝ) := {x|0≤x.2 ∧ x.2≤x.1}
  have h : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  convert (measurable_fst.inv.indicator h) using 1
  funext x;by_cases hx:x∈S <;> simp only [S,mem_setOf_eq] at hx <;> simp [uniformPdf,S,hx]

theorem raw_meas (m j : ℕ) : Measurable (rawPdf m j) := by
  apply ((weight_meas.div_const _).comp measurable_fst).mul
  apply Finset.measurable_prod;intro i _
  exact uniform_meas.comp ((by dsimp [safeWidth];fun_prop : Measurable (fun p : ℝ×(Fin j→ℝ)=>safeWidth m p.1)).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem raw_nn (m j : ℕ) (x : ℝ×(Fin j→ℝ)) : 0≤rawPdf m j x :=
  mul_nonneg (div_nonneg (weight_nonneg _) weight_pos.le)
    (Finset.prod_nonneg fun i _=>indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) _)

theorem row_meas (m j l : ℕ) : Measurable (rowPdf m j l) := by
  apply ((raw_meas m j).comp measurable_fst).mul
  exact Finset.measurable_prod _ fun i _=>(noise_meas m i).comp ((measurable_pi_apply i).comp measurable_snd)

theorem row_density (m j l : ℕ) : rowLaw m j l = densityMeasure (rowPdf m j l) := by
  let U : Measure (Fin j→ℝ) := Measure.pi fun _=>unitLaw
  let W : Measure (Fin l→ℝ) := Measure.pi fun i=>noiseLaw m i
  let F := fun p : ℝ×(Fin j→ℝ)=> (p.1,fun i => safeWidth m p.1*p.2 i)
  have fM : Measurable F := by unfold F safeWidth;fun_prop
  have projection : MeasurePreserving (fun o : Seeds => ((o.1.1,fun i:Fin j=>o.1.2 i),fun i:Fin l=>o.2 i))
      (seeds m) ((latent.prod U).prod W) :=
    ((MeasurePreserving.id latent).prod (fin_coords (fun _=>unitLaw) j)).prod (fin_coords (noiseLaw m) l)
  have fact : rowLaw m j l=((latent.prod U).map F).prod W := by
    conv_rhs => rw [←(MeasurePreserving.id W).map_eq,Measure.map_prod_map _ _ fM measurable_id]
    change (seeds m).map (draw m j l) = ((latent.prod U).prod W).map _
    rw [←projection.map_eq,Measure.map_map (fM.prodMap measurable_id) projection.measurable];rfl
  letI : IsProbabilityMeasure (densityMeasure (normalizedDensity latentWeight)) := inferInstanceAs (IsProbabilityMeasure latent)
  have law : (latent.prod U).map F=densityMeasure (rawPdf m j) := by
    apply extend_density (p:=normalizedDensity latentWeight) (T:=fun (p : ℝ×(Fin j→ℝ)) i => safeWidth m p.1*p.2 i) (q:=fun p : ℝ×(Fin j→ℝ)=>∏i:Fin j,uniformPdf (safeWidth m p.1) (p.2 i)) U (weight_meas.div_const _) (fun x=>div_nonneg (weight_nonneg x) weight_pos.le)
      (by unfold safeWidth;fun_prop)
    · apply Finset.measurable_prod;intro i _
      exact uniform_meas.comp ((by dsimp [safeWidth];fun_prop : Measurable (fun p : ℝ×(Fin j→ℝ)=>safeWidth m p.1)).prodMk ((measurable_pi_apply i).comp measurable_snd))
    · intro z
      let ν := (unitLaw.map (fun u => safeWidth m z*u))
      have lawν : ν=densityMeasure (uniformPdf (safeWidth m z)) := uniform_scale (safe_pos ..)
      haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (μ:=unitLaw) (f:=(safeWidth m z*·)) (by fun_prop)).mpr inferInstance
      haveI : IsProbabilityMeasure (densityMeasure (uniformPdf (safeWidth m z))) := lawν ▸ (inferInstance : IsProbabilityMeasure ν)
      have meas : Measurable (uniformPdf (safeWidth m z)) := measurable_const.indicator measurableSet_Icc
      have nn (t) : 0≤uniformPdf (safeWidth m z) t := indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) t
      have h := (fintype_law (ι:=Fin j) (fun _=>unitLaw) (fun _=>ν) (fun _ u=>safeWidth m z*u) (fun _=>⟨by fun_prop,rfl⟩)).map_eq
      exact h.trans (by simp_rw [lawν]; exact dens_pi _ (fun _=>meas) (fun _=>nn) (fun _=>dens_integrable meas nn))
  have Wlaw : W=densityMeasure (fun p : Fin l→ℝ => ∏i:Fin l,noisePdf m i (p i)) := by
    letI (i : Fin l) : IsProbabilityMeasure (densityMeasure (noisePdf m i)) := noise_density m i ▸ (inferInstance : IsProbabilityMeasure (noiseLaw m i))
    dsimp [W];simp_rw [noise_density]
    exact dens_pi (ι:=Fin l) (fun (i:Fin l)=>noisePdf m i) (fun i=>noise_meas m i) (fun i=>noise_nn m i) (fun i=>dens_integrable (noise_meas m i) (noise_nn m i))
  rw [fact,law,Wlaw]
  exact dens_prod (raw_meas ..) (Finset.measurable_prod _ fun i _=>(noise_meas m i).comp (measurable_pi_apply i)) (raw_nn m j)

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

theorem pos_mul {x y:ℝ} (hx:0≤x) (hy:0≤y) : 0<x*y ↔ 0<x ∧ 0<y := by
  constructor
  · intro h
    constructor
    · apply lt_of_le_of_ne hx;intro e;simp [←e] at h
    · apply lt_of_le_of_ne hy;intro e;simp [←e] at h
  · rintro ⟨a,b⟩;exact mul_pos a b

theorem pos_prod {ι:Type*} {s:Finset ι} {f:ι→ℝ} (nn:∀i∈s,0≤f i) :
    0<∏i∈s,f i ↔ ∀i∈s,0<f i := by
  constructor
  · intro h i hi
    apply lt_of_le_of_ne (nn i hi);intro eq
    have Z := Finset.prod_eq_zero hi eq.symm
    linarith
  · exact Finset.prod_pos

/-- Basic closure of nonnegative log-concave densities under independent products. -/
def LogDensity {A : Type*} [AddCommMonoid A] [Module ℝ A] (f : A→ℝ) :=
  ConvexOn ℝ {x|0<f x} (information f)

theorem logDensity_prod {A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B] [Module ℝ B]
    {f:A→ℝ} {g:B→ℝ} (nf:∀x,0≤f x) (ng:∀x,0≤g x) (lf:LogDensity f) (lg:LogDensity g) :
    LogDensity (fun p:A×B=>f p.1*g p.2) := by
  have pos (p:A×B) : 0<f p.1*g p.2 ↔ 0<f p.1 ∧ 0<g p.2 := pos_mul (nf _) (ng _)
  have cv : Convex ℝ {p:A×B | 0<f p.1*g p.2} := by
    intro x hx y hy a b ha hb hab
    exact (pos _).mpr ⟨lf.1 ((pos x).mp hx).1 ((pos y).mp hy).1 ha hb hab,
      lg.1 ((pos x).mp hx).2 ((pos y).mp hy).2 ha hb hab⟩
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  have d (p:A×B) (hp:0<f p.1*g p.2) : information (fun t:A×B=>f t.1*g t.2) p=information f p.1+information g p.2 := by
    simp [information,Real.log_mul ((pos p).mp hp).1.ne' ((pos p).mp hp).2.ne',add_comm]
  rw [d _ (cv hx hy ha hb hab),d x hx,d y hy]
  have F := lf.2 ((pos x).mp hx).1 ((pos y).mp hy).1 ha hb hab
  have G := lg.2 ((pos x).mp hx).2 ((pos y).mp hy).2 ha hb hab
  simpa [smul_eq_mul,mul_add,add_add_add_comm] using add_le_add F G

theorem logDensity_pi {ι:Type*} [Fintype ι] {A:ι→Type*} [∀i,AddCommMonoid (A i)] [∀i,Module ℝ (A i)]
    (f:∀i,A i→ℝ) (nf:∀i x,0≤f i x) (lf:∀i,LogDensity (f i)) :
    LogDensity (fun p:∀i,A i=>∏i,f i (p i)) := by
  classical
  have pos (p:∀i,A i) : 0<∏i,f i (p i) ↔ ∀i,0<f i (p i) := by
    simpa using pos_prod (s:=Finset.univ) (fun i _=>nf i (p i))
  have cv : Convex ℝ {p:∀i,A i | 0<∏i,f i (p i)} := by
    intro x hx y hy a b ha hb hab
    exact (pos _).mpr fun i=>(lf i).1 ((pos _).mp hx i) ((pos _).mp hy i) ha hb hab
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  have d (p:∀i,A i) (hp:0<∏i,f i (p i)) : information (fun t:∀i,A i=>∏i,f i (t i)) p=∑i,information (f i) (p i) := by
    simp [information,Real.log_prod (fun i _=>((pos p).mp hp i).ne')]
  rw [d _ (cv hx hy ha hb hab),d _ hx,d _ hy]
  change _≤a*(_)+b*(_)
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>(lf i).2 ((pos _).mp hx i) ((pos _).mp hy i) ha hb hab)

theorem info_pi_ae {ι : Type*} [Fintype ι] {A : ι→Type*} [∀i,MeasureSpace (A i)]
    (f:∀i,A i→ℝ) (mf:∀i, Measurable (f i)) (nf:∀i x,0≤f i x)
    [∀i, IsProbabilityMeasure (densityMeasure (f i))] :
    ∀ᵐp ∂Measure.pi (fun i=>densityMeasure (f i)),
      information (fun t:∀i,A i=>∏i,f i (t i)) p=∑i,information (f i) (p i) := by
  have hi (i:ι) : ∀ᵐx ∂densityMeasure (f i),0<f i x := (ae_withDensity_iff (mf i).ennreal_ofReal).mpr
    (ae_of_all _ (fun _ h=>ENNReal.ofReal_ne_zero_iff.mp h))
  have all := ae_all_iff.mpr (fun i=>(measurePreserving_eval (fun i=>densityMeasure (f i)) i).quasiMeasurePreserving.ae (hi i))
  filter_upwards [all] with p hp
  simp [information,Real.log_prod (fun i _=>(hp i).ne')]

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def noiseSet (m i : ℕ) := if active m i then Ioi (0:ℝ) else Icc (0:ℝ) 1
def noiseEnergy (m i : ℕ) (w : ℝ) := if active m i then w else 0
def noiseSum (m : ℕ) {l : ℕ} (w : Fin l→ℝ) := ∑i:Fin l,noiseEnergy m i (w i)
def rowEnergy (m j l : ℕ) (p : Row j l) := energy m j p.1.1+noiseSum m p.2
def rowSupport (m j l : ℕ) : Set (Row j l) :=
  {p | p.1.1∈trunc ∧ (∀i, p.1.2 i∈Icc 0 (1+amp m*p.1.1)) ∧ ∀i:Fin l,p.2 i∈noiseSet m i}

theorem noise_pos_iff (m i : ℕ) (w : ℝ) : 0<noisePdf m i w ↔ w∈noiseSet m i := by
  by_cases a:active m i <;> by_cases pos:0<w <;> by_cases h:w∈Icc (0:ℝ) 1 <;> simp [noisePdf,expPdf,unitPdf,noiseSet,a,h,pos,exp_pos]
theorem noise_on {m i : ℕ} {w : ℝ} (h : w∈noiseSet m i) : noisePdf m i w=exp (-noiseEnergy m i w) := by
  by_cases a:active m i <;> simp [noiseSet,a] at h <;> simp [noisePdf,expPdf,unitPdf,noiseEnergy,a,h]

theorem row_nn (m j l : ℕ) (p : Row j l) : 0≤rowPdf m j l p :=
  mul_nonneg (raw_nn ..) (Finset.prod_nonneg fun _ _=>noise_nn ..)

theorem row_pos {m j l : ℕ} (hm : 0<m) (p : Row j l) :
    0<rowPdf m j l p ↔ p∈rowSupport m j l := by
  let z := p.1.1
  have hn : 0≤normalizedDensity latentWeight z := div_nonneg (weight_nonneg _) weight_pos.le
  have un (i : Fin j) : 0≤uniformPdf (safeWidth m z) (p.1.2 i) := indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) _
  have lp : 0<normalizedDensity latentWeight z ↔ z∈trunc := by
    rw [normalizedDensity,div_pos_iff_of_pos_right weight_pos];by_cases h:z∈trunc <;> simp [latentWeight,h,exp_pos]
  have up (i:Fin j) : 0<uniformPdf (safeWidth m z) (p.1.2 i) ↔ p.1.2 i∈Icc 0 (safeWidth m z) := by
    by_cases h:p.1.2 i∈Icc 0 (safeWidth m z) <;> simp [uniformPdf,h,safe_pos]
  change 0<(normalizedDensity latentWeight z * ∏i:Fin j,uniformPdf (safeWidth m z) (p.1.2 i))*(∏i:Fin l,noisePdf m i (p.2 i)) ↔ _
  rw [pos_mul (mul_nonneg hn (Finset.prod_nonneg fun i _=>un i)) (Finset.prod_nonneg (fun i _=>noise_nn ..)),
    pos_mul hn (Finset.prod_nonneg fun i _=>un i), pos_prod (fun i _=>un i),
    pos_prod (fun i _=>noise_nn ..),lp]
  simp only [Finset.mem_univ,forall_const,up,noise_pos_iff]
  change ((_ ∧ _) ∧ _) ↔ z∈trunc ∧ _ ∧ _
  constructor
  · rintro ⟨⟨hz,ys⟩,ws⟩;exact ⟨hz,by simpa [width_eq hm hz] using ys,ws⟩
  · rintro ⟨hz,ys,ws⟩;exact ⟨⟨hz,by simpa [width_eq hm hz] using ys⟩,ws⟩

theorem row_info_at {m j l : ℕ} (hm : 0<m) {p : Row j l} (hp : p∈rowSupport m j l) :
    information (rowPdf m j l) p = rowEnergy m j l p + log (massOf latentWeight) := by
  obtain ⟨hz,hy,hw⟩ := hp
  have P := width_pos hm hz
  have up (i:Fin j) : uniformPdf (safeWidth m p.1.1) (p.1.2 i)=(1+amp m*p.1.1)⁻¹ := by simp [uniformPdf,width_eq hm hz,hy i]
  have ep := Finset.prod_pos (s:=Finset.univ) (fun (i:Fin l) _=> (noise_pos_iff m i _).mpr (hw i))
  simp only [information,rowPdf,rawPdf,up,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    normalizedDensity,latentWeight,indicator_of_mem hz]
  rw [Real.log_mul (mul_pos (div_pos (exp_pos _) weight_pos) (pow_pos (inv_pos.mpr P) _)).ne' ep.ne',
    Real.log_mul (div_pos (exp_pos _) weight_pos).ne' (pow_pos (inv_pos.mpr P) _).ne',
    Real.log_div (exp_pos _).ne' weight_pos.ne',Real.log_exp,Real.log_pow,Real.log_inv,
    Real.log_prod (fun (i:Fin l) _=>((noise_pos_iff ..).mpr (hw i)).ne')]
  simp_rw [noise_on (hw _),Real.log_exp,Finset.sum_neg_distrib];unfold rowEnergy energy stepLog noiseSum;ring

theorem row_shape {m j l : ℕ} (hm : 0<m) (hj : j≤m) :
    ConvexOn ℝ {p | 0<rowPdf m j l p} (information (rowPdf m j l)) := by
  have S : {p | 0<rowPdf m j l p}=rowSupport m j l := Set.ext (row_pos hm)
  rw [S]
  have sc : Convex ℝ (rowSupport m j l) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨xz,xy,xw⟩:=hx;obtain ⟨yz,yy,yw⟩:=hy
    refine ⟨(convex_Icc _ _) xz yz ha hb hab,fun i=>?_,fun i=>?_⟩
    · change 0≤a*x.1.2 i+b*y.1.2 i ∧ a*x.1.2 i+b*y.1.2 i≤1+amp m*(a*x.1.1+b*y.1.1)
      obtain ⟨x0,x1⟩:=xy i;obtain ⟨y0,y1⟩:=yy i
      refine ⟨by positivity,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
    · have cv : Convex ℝ (noiseSet m i) := by unfold noiseSet;split <;> first | exact convex_Ioi _ | exact convex_Icc _ _
      exact cv (xw i) (yw i) ha hb hab
  refine ⟨sc,?_⟩
  intro x hx y hy a b ha hb hab
  rw [row_info_at hm (sc hx hy ha hb hab),row_info_at hm hx,row_info_at hm hy]
  have c := (energy_convex hm hj).2 hx.1 hy.1 ha hb hab
  have eq : noiseSum m (a • x.2+b • y.2)=a*noiseSum m x.2+b*noiseSum m y.2 := by
    unfold noiseSum;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;by_cases h:active m i <;> simp [noiseEnergy,h,Pi.smul_apply,smul_eq_mul]
  change energy m j (a*x.1.1+b*y.1.1)+noiseSum m (a • x.2+b • y.2)+_≤a*(_+_)+b*(_+_)
  rw [eq];dsimp [rowEnergy];change energy m j (a*x.1.1+b*y.1.1)≤a*energy m j x.1.1+b*energy m j y.1.1 at c
  nlinarith [congrArg (fun t : ℝ => t*log (massOf latentWeight)) hab]

theorem row_info_ae {m j l : ℕ} (hm:0<m) :
    ∀ᵐ p ∂rowLaw m j l, information (rowPdf m j l) p = rowEnergy m j l p + log (massOf latentWeight) := by
  rw [row_density];apply (ae_withDensity_iff (f:=fun p=>ENNReal.ofReal (rowPdf m j l p)) (row_meas ..).ennreal_ofReal).mpr
  filter_upwards with p h;apply row_info_at hm ((row_pos hm p).mp (ENNReal.ofReal_ne_zero_iff.mp h))

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal

theorem mean_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ→ℝ} {C : ℝ}
    (mf : Measurable f) (bd : ∀ᵐz ∂μ, |f z|≤C) : |∫z,f z ∂μ|≤C := by
  have i := MemLp.of_bound (p:= (1:ℝ≥0∞)) mf.aestronglyMeasurable C bd
  have A := norm_integral_le_integral_norm (μ:=μ) f
  have Q := integral_mono_ae (memLp_one_iff_integrable.mp i).norm (integrable_const C) bd
  simpa [Real.norm_eq_abs] using A.trans Q

theorem variance_approx {m j : ℕ} (hm : 0<m) (hj : j≤m) :
    |variance (energy m j) latent - (slope m j)^2*latentVariance|≤4*slope m j+2 := by
  let T := slope m j
  let U := energy m j
  let V := fun z : ℝ => T*z
  have t0 : 0≤T := slope_nonneg hm _
  have u_m : Measurable U := energy_meas .. 
  have v_m : Measurable V := measurable_const.mul measurable_id
  have u_lp : MemLp U 2 latent := energy_lp hm hj
  have v_lp : MemLp V 2 latent := latent_lp.const_mul T
  have vb : ∀ᵐ z ∂latent,|V z|≤T := latent_support.mono fun z hz => by
    dsimp [V];rw [abs_mul,abs_of_nonneg t0]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hz : |z|≤1) t0
  have ub : ∀ᵐ z ∂latent,|U z|≤1+T := latent_support.mono fun _ hz => energy_bound hm hj hz
  have err : ∀ᵐ z ∂latent, |U z-V z|≤1 := latent_support.mono fun _ hz => energy_approx hm hj hz
  have diff {x y:ℝ} (xy:|x-y|≤1) (by' : |y|≤T) (bx : |x|≤1+T) : |x^2-y^2|≤1+2*T := by
    rw [sq_sub_sq,abs_mul]
    have b := (abs_add_le x y).trans (add_le_add bx by')
    nlinarith [mul_le_mul_of_nonneg_right xy (abs_nonneg (x+y))]
  have hmean : |(∫z,U z ∂latent)-(∫z,V z ∂latent)|≤1 := by
    rw [←integral_sub (u_lp.integrable (by norm_num)) (v_lp.integrable (by norm_num))]
    exact mean_abs_le (u_m.sub v_m) err
  have hm2 := diff hmean (mean_abs_le v_m vb) (mean_abs_le u_m ub)
  have he2 : |(∫z,(U z)^2 ∂latent)-(∫z,(V z)^2 ∂latent)|≤1+2*T := by
    rw [←integral_sub u_lp.integrable_sq v_lp.integrable_sq]
    exact mean_abs_le ((u_m.pow_const 2).sub (v_m.pow_const 2)) (by
      filter_upwards [err,vb,ub] with z he hv hu;exact diff he hv hu)
  have vv : variance V latent=T^2*latentVariance := by
    simpa [V,latentVariance] using (variance_const_mul (μ:=latent) (X:=id) T)
  change |variance U latent - T^2*latentVariance| ≤ 4*T+2
  rw [←vv,variance_eq_sub u_lp,variance_eq_sub v_lp]
  change |((∫z,(U z)^2 ∂latent)-(∫z,U z ∂latent)^2)-((∫z,(V z)^2 ∂latent)-(∫z,V z ∂latent)^2)|≤_
  rw [show ((∫z,(U z)^2 ∂latent)-(∫z,U z ∂latent)^2)-((∫z,(V z)^2 ∂latent)-(∫z,V z ∂latent)^2) =
    ((∫z,(U z)^2 ∂latent)-(∫z,(V z)^2 ∂latent))-((∫z,U z ∂latent)^2-(∫z,V z ∂latent)^2) by ring]
  exact (abs_sub _ _).trans (by linarith)

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def noises (m l : ℕ) := Measure.pi fun i : Fin l=>noiseLaw m i
instance (m l : ℕ) : IsProbabilityMeasure (noises m l) := by unfold noises;infer_instance
def summary {j l : ℕ} (p:Row j l) := (p.1.1,p.2)
theorem summary_pres (m j l : ℕ) : MeasurePreserving (summary (j:=j) (l:=l)) (rowLaw m j l) (latent.prod (noises m l)) := by
  have ms : Measurable (summary (j:=j) (l:=l)) := by unfold summary;fun_prop
  have mp := (measurePreserving_fst (μ:=latent) (ν:=Measure.infinitePi (fun _ : ℕ=>unitLaw))).prod (fin_coords (noiseLaw m) l)
  exact ⟨ms,by rw [rowLaw,Measure.map_map ms (draw_meas ..)];exact mp.map_eq⟩

theorem noise_energy_meas (m i : ℕ) : Measurable (noiseEnergy m i) := by unfold noiseEnergy;by_cases h:active m i <;> simp [h] <;> fun_prop
theorem noise_sum_meas (m l : ℕ) : Measurable (@noiseSum m l) := by unfold noiseSum;exact Finset.measurable_sum _ fun i _=>(noise_energy_meas m i).comp (measurable_pi_apply i)
theorem row_energy_meas (m j l : ℕ) : Measurable (rowEnergy m j l) :=
  ((energy_meas ..).comp (measurable_fst.comp measurable_fst)).add ((noise_sum_meas ..).comp measurable_snd)
theorem noise_energy_lp (m i : ℕ) : MemLp (noiseEnergy m i) 2 (noiseLaw m i) := by
  by_cases h : active m i
  · rw [show noiseEnergy m i=id by funext x;simp [noiseEnergy,h]];simpa [noiseLaw,h] using exp_stats.1
  · rw [show noiseEnergy m i=(fun _=>0) by funext x;simp [noiseEnergy,h]];exact memLp_const 0
theorem noise_var (m i : ℕ) : variance (noiseEnergy m i) (noiseLaw m i)=if active m i then 1 else 0 := by
  by_cases h:active m i
  · rw [show noiseEnergy m i=id by funext x;simp [noiseEnergy,h]];simpa [noiseLaw,h] using exp_stats.2.2
  · rw [show noiseEnergy m i=(0:ℝ→ℝ) by funext x;simp [noiseEnergy,h]];simp [h]
theorem noise_mean (m i : ℕ) : (∫z,noiseEnergy m i z ∂noiseLaw m i)=if active m i then 1 else 0 := by
  by_cases h:active m i
  · simpa [noiseEnergy,noiseLaw,h] using exp_stats.2.1
  · simp [noiseEnergy,noiseLaw,h]

theorem noise_sum_lp (m l : ℕ) : MemLp (@noiseSum m l) 2 (noises m l) := by
  apply memLp_finsetSum (f:=fun (i:Fin l) (w:Fin l→ℝ)=>noiseEnergy m i (w i));intro i _; exact (noise_energy_lp m i).comp_measurePreserving (measurePreserving_eval _ i)

theorem count_fin {m l:ℕ} (hl:l≤m) : (∑i:Fin l,if active m i then (1:ℝ) else 0)=count m l := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>if active m i then (1:ℝ) else 0)]
  exact_mod_cast count_eq_sum hl

theorem noise_sum_var {m l:ℕ} (hl:l≤m) : variance (@noiseSum m l) (noises m l)=count m l := by
  have H := variance_sum_pi (fun (i:Fin l)=>noise_energy_lp m i)
  simp_rw [noise_var] at H
  rw [← count_fin hl]
  convert H using 2 <;> first | rfl | (funext p;simp [noiseSum,Finset.sum_apply])
theorem push_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ:Measure A} {ν:Measure B} {p:A→B} (h:MeasurePreserving p μ ν) {f:B→ℝ} (m:Measurable f) :
    (∫x,f (p x) ∂μ)=∫y,f y ∂ν := by rw [←integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq]
theorem noise_sum_mean {m l : ℕ} (hl:l≤m) : (∫ w,noiseSum m w ∂noises m l)=count m l := by
  unfold noiseSum;rw [integral_finsetSum,←count_fin hl]
  · apply Finset.sum_congr rfl;intro i _
    exact (push_integral (measurePreserving_eval _ i) (noise_energy_meas ..)).trans (noise_mean ..)
  · intro i _;exact ((noise_energy_lp m i).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)


end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def summaryEnergy (m j l:ℕ) : (ℝ×(Fin l→ℝ))→ℝ :=
  (fun p=>energy m j p.1)+(fun p=>noiseSum m p.2)

set_option maxHeartbeats 40000 in
theorem summary_lp {m j l:ℕ} (hm:0<m) (hj:j≤m) :
    MemLp (summaryEnergy m j l) 2 (latent.prod (noises m l)) := by
  unfold summaryEnergy
  apply MemLp.add
  · exact (energy_lp hm hj).comp_fst (noises m l)
  · exact (noise_sum_lp m l).comp_snd latent

set_option maxHeartbeats 40000 in
theorem row_lp {m j l:ℕ} (hm:0<m) (hj:j≤m) : MemLp (rowEnergy m j l) 2 (rowLaw m j l) := by
  have e : rowEnergy m j l=summaryEnergy m j l ∘ summary (j:=j) (l:=l) := rfl
  rw [e]
  exact (summary_lp hm hj).comp_measurePreserving (summary_pres m j l)

theorem row_var {m j l:ℕ} (hm:0<m) (hj:j≤m) (hl:l≤m) :
    variance (rowEnergy m j l) (rowLaw m j l)=variance (energy m j) latent+count m l := by
  have hf : Measurable (fun a:ℝ×(Fin l→ℝ) => energy m j a.1+noiseSum m a.2) :=
    ((energy_meas ..).comp measurable_fst).add ((noise_sum_meas ..).comp measurable_snd)
  exact ((summary_pres m j l).variance_fun_comp hf.aemeasurable).trans
    ((variance_add_prod (energy_lp hm hj) (noise_sum_lp m l)).trans (by rw [noise_sum_var hl]))

theorem row_mean {m j l:ℕ} (hm:0<m) (hj:j≤m) (hl:l≤m) :
    (∫p,rowEnergy m j l p ∂rowLaw m j l)=(∫z,energy m j z ∂latent)+count m l := by
  have hf : Measurable (fun a:ℝ×(Fin l→ℝ) => energy m j a.1+noiseSum m a.2) :=
    ((energy_meas ..).comp measurable_fst).add ((noise_sum_meas ..).comp measurable_snd)
  rw [show (∫p,rowEnergy m j l p ∂rowLaw m j l)=_ from push_integral (summary_pres m j l) hf]
  rw [integral_add (((energy_lp hm hj).integrable (by norm_num)).comp_fst _) (((noise_sum_lp m l).integrable (by norm_num)).comp_snd _),
    integral_fun_fst (energy m j),integral_fun_snd (@noiseSum m l),noise_sum_mean hl];simp

theorem row_var_error {m j l:ℕ} (hm:0<m) (hj:j≤m) (hl:l≤j) (close:j≤l+1) :
    |variance (rowEnergy m j l) (rowLaw m j l)-(1+(j:ℝ)+l)/4|≤4*slope m j+5 := by
  rw [row_var hm hj (hl.trans hj)]
  have A:=variance_approx hm hj
  have Q:=quota_error (hl.trans hj)
  have A' : |(count m l:ℝ)-quota m j|≤2 := by
    have diff : |quota m l-quota m j|≤1 := by
      rcases Nat.eq_or_lt_of_le hl with e|e
      · simp [e]
      · have eq : j=l+1 := by omega
        have H := quota_step (show l<m by omega)
        rw [eq];exact abs_le.mpr ⟨by linarith [H.2],by linarith [H.1]⟩
    exact (abs_sub_le _ (quota m l) _).trans (by linarith)
  rw [quota] at A'
  have JL : (l:ℝ)≤j := by exact_mod_cast hl
  have LJ : (j:ℝ)≤l+1 := by exact_mod_cast close
  obtain ⟨a,b⟩:=abs_le.mp A
  obtain ⟨c,d⟩:=abs_le.mp A'
  apply abs_le.mpr;constructor <;> nlinarith

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

abbrev Path := ∀k,Row (blockSize k) (blockSize k)
abbrev Past (k : ℕ) := ∀i:Fin k,Row (blockSize i) (blockSize i)
abbrev Prefix (k j l : ℕ) := Past k × Row j l

def underlying := Measure.infinitePi (fun k=>seeds (blockSize k))
instance : IsProbabilityMeasure underlying := by unfold underlying;infer_instance

def makePath (ω : ℕ→Seeds) : Path := fun k=>draw (blockSize k) (blockSize k) (blockSize k) (ω k)
theorem makePath_meas : Measurable makePath := measurable_pi_iff.mpr fun k=>(draw_meas ..).comp (measurable_pi_apply k)
def process : ProbabilityMeasure Path := ProbabilityMeasure.map (⟨underlying,inferInstance⟩ : ProbabilityMeasure (ℕ→Seeds)) makePath

def pastLaw (k : ℕ) : Measure (Past k) := Measure.pi (fun i => rowLaw (blockSize i) (blockSize i) (blockSize i))
instance (k) : IsProbabilityMeasure (pastLaw k) := by unfold pastLaw;infer_instance
def prefixLaw (k j l : ℕ) : Measure (Prefix k j l) := (pastLaw k).prod (rowLaw (blockSize k) j l)
instance (k j l) : IsProbabilityMeasure (prefixLaw k j l) := by unfold prefixLaw;infer_instance

def projection {k j l : ℕ} (hj : j≤blockSize k) (hl : l≤blockSize k) (p:Path) : Prefix k j l :=
  (fun i => p i,trim hj hl (p k))
theorem projection_meas {k j l : ℕ} (hj : j≤blockSize k) (hl : l≤blockSize k) : Measurable (projection hj hl) := by
  unfold projection trim;fun_prop

theorem seed_split (k : ℕ) : MeasurePreserving (fun o : ℕ→Seeds => (fun i :Fin k=>o i,o k))
    underlying ((Measure.pi fun i:Fin k=>seeds (blockSize i)).prod (seeds (blockSize k))) := by
  let μ := fun i:Fin (k+1)=>seeds (blockSize i)
  have S := measurePreserving_piFinSuccAbove μ (Fin.last k)
  have R := Measure.measurePreserving_swap.comp S
  have F := R.comp (fin_coords (fun n=>seeds (blockSize n)) (k+1))
  simp [μ,Fin.succAbove_last,MeasurableEquiv.piFinSuccAbove,Function.comp_def] at F
  unfold underlying
  convert F using 1
  funext x;apply Prod.ext
  · funext i;rfl
  · rfl

theorem projection_law {k j l : ℕ} (hj : j≤blockSize k) (hl : l≤blockSize k) :
    MeasurePreserving (projection hj hl) (process : Measure Path) (prefixLaw k j l) := by
  have past := fintype_law (ι:=Fin k) (fun i=>seeds (blockSize i)) (fun i=>rowLaw (blockSize i) (blockSize i) (blockSize i))
    (fun i=>draw (blockSize i) (blockSize i) (blockSize i)) (fun i=>⟨draw_meas ..,rfl⟩)
  have current : MeasurePreserving (draw (blockSize k) j l) (seeds (blockSize k)) (rowLaw (blockSize k) j l) := ⟨draw_meas ..,rfl⟩
  refine ⟨projection_meas hj hl,?_⟩
  change (underlying.map makePath).map _=_
  rw [Measure.map_map (projection_meas ..) makePath_meas]
  exact ((past.prod current).comp (seed_split k)).map_eq

def pastPdf (k : ℕ) (p:Past k) := ∏i:Fin k,rowPdf (blockSize i) (blockSize i) (blockSize i) (p i)
def prefixPdf (k j l : ℕ) (p:Prefix k j l) := pastPdf k p.1 * rowPdf (blockSize k) j l p.2
theorem past_nn (k) (p : Past k) : 0≤pastPdf k p := Finset.prod_nonneg fun _ _=>row_nn ..
theorem past_meas (k:ℕ) : Measurable (pastPdf k) := Finset.measurable_prod _ fun i _=>(row_meas ..).comp (measurable_pi_apply i)
theorem prefix_nn (k j l) (p : Prefix k j l) : 0≤prefixPdf k j l p := mul_nonneg (past_nn ..) (row_nn ..)
theorem prefix_meas (k j l) : Measurable (prefixPdf k j l) := ((past_meas _).comp measurable_fst).mul ((row_meas ..).comp measurable_snd)

theorem past_density (k) : pastLaw k=densityMeasure (pastPdf k) := by
  let m (i:Fin k):=blockSize i
  letI (i:Fin k) : IsProbabilityMeasure (densityMeasure (rowPdf (m i) (m i) (m i))) :=
    row_density .. ▸ (inferInstance : IsProbabilityMeasure (rowLaw (m i) (m i) (m i)))
  unfold pastLaw;simp_rw [row_density]
  exact dens_pi (fun (i:Fin k)=>rowPdf (m i) (m i) (m i)) (fun _=>row_meas ..) (fun i=>row_nn _ _ _) (fun _=>dens_integrable (row_meas ..) (row_nn _ _ _))
theorem prefix_density (k j l) : prefixLaw k j l=densityMeasure (prefixPdf k j l) := by
  rw [prefixLaw,past_density,row_density];exact dens_prod (past_meas _) (row_meas ..) (past_nn _)

theorem prefix_shape {k j l : ℕ} (hj:j≤blockSize k) :
    LogDensity (prefixPdf k j l) := by
  apply logDensity_prod (past_nn _) (row_nn _ _ _) _ (row_shape (size_pos k) hj)
  exact logDensity_pi _ (fun i=>row_nn _ _ _) (fun (i:Fin k)=>row_shape (size_pos i) le_rfl)

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def pastEnergy (k:ℕ) (p:Past k) := ∑i:Fin k,rowEnergy (blockSize i) (blockSize i) (blockSize i) (p i)
def prefixEnergy (k j l : ℕ) (p:Prefix k j l) := pastEnergy k p.1+rowEnergy (blockSize k) j l p.2

theorem past_lp (k:ℕ) : MemLp (pastEnergy k) 2 (pastLaw k) := by
  apply memLp_finsetSum (f:=fun (i:Fin k) (p:Past k)=>rowEnergy (blockSize i) (blockSize i) (blockSize i) (p i));intro i _
  exact (row_lp (size_pos i) le_rfl).comp_measurePreserving (measurePreserving_eval _ i)
theorem prefix_lp {k j l:ℕ} (hj:j≤blockSize k) : MemLp (prefixEnergy k j l) 2 (prefixLaw k j l) :=
  ((past_lp k).comp_fst _).add ((row_lp (size_pos k) hj).comp_snd _)

theorem past_info (k:ℕ) : ∀ᵐ p ∂pastLaw k,information (pastPdf k) p=pastEnergy k p+k*log (massOf latentWeight) := by
  let m (i:Fin k):=blockSize i
  letI (i:Fin k) : IsProbabilityMeasure (densityMeasure (rowPdf (m i) (m i) (m i))) :=
    row_density .. ▸ (inferInstance : IsProbabilityMeasure (rowLaw (m i) (m i) (m i)))
  have pi := info_pi_ae (fun (i:Fin k)=>rowPdf (m i) (m i) (m i)) (fun _=>row_meas ..) (fun i=>row_nn _ _ _)
  simp_rw [←row_density] at pi
  have ae (i:Fin k) := (measurePreserving_eval (fun i:Fin k=>rowLaw (m i) (m i) (m i)) i).quasiMeasurePreserving.ae (row_info_ae (size_pos i))
  filter_upwards [pi,ae_all_iff.mpr ae] with p hp he
  change information (fun p:Past k=>∏i,rowPdf (m i) (m i) (m i) (p i)) p=_
  rw [hp];simp_rw [he];simp [pastEnergy,m,Finset.sum_add_distrib]

theorem prefix_info {k j l:ℕ} : ∀ᵐ p ∂prefixLaw k j l,information (prefixPdf k j l) p=
    prefixEnergy k j l p+(k+1)*log (massOf latentWeight) := by
  have S : ∀ᵐp ∂prefixLaw k j l,0<prefixPdf k j l p := by
    rw [prefix_density];exact (ae_withDensity_iff (prefix_meas ..).ennreal_ofReal).mpr (ae_of_all _ (fun p h=>ENNReal.ofReal_ne_zero_iff.mp h))
  have first := (measurePreserving_fst (μ:=pastLaw k) (ν:=rowLaw (blockSize k) j l)).quasiMeasurePreserving.ae (past_info k)
  have last := (measurePreserving_snd (μ:=pastLaw k) (ν:=rowLaw (blockSize k) j l)).quasiMeasurePreserving.ae (row_info_ae (j:=j) (l:=l) (size_pos k))
  filter_upwards [S,first,last] with p hp h₁ h₂
  have H := (pos_mul (past_nn k p.1) (row_nn ..)).mp hp
  have id : information (prefixPdf k j l) p = information (pastPdf k) p.1+information (rowPdf (blockSize k) j l) p.2 := by
    simp [information,prefixPdf,Real.log_mul H.1.ne' H.2.ne',add_comm]
  rw [id,h₁,h₂];unfold prefixEnergy;ring

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def coords (k j l : ℕ) := start k+1+j+l
theorem start_add (k:ℕ) : start k=∑i:Fin k,(1+2*blockSize i) := by
  induction k with
  | zero => simp [start]
  | succ k ih => rw [start_succ,Fin.sum_univ_castSucc,ih];simp;omega
theorem start_big (k:ℕ) : k^4≤start k := by
  cases k with
  | zero => simp [start]
  | succ k =>
    have h:=Nat.pow_le_pow_left (Nat.succ_le_succ (start_ge k)) 4
    change (k+1)^4≤(start k+1)^4 at h
    rw [start_succ];unfold blockSize;omega

theorem all_lengths {n:ℕ} (hn:0<n) :
    ∃ k j l, j≤blockSize k ∧ l≤j ∧ j≤l+1 ∧ coords k j l=n := by
  obtain ⟨k,hk,hl⟩:=covers (n-1)
  rw [start_succ] at hl
  let b:=n-1-start k
  refine ⟨k,(b+1)/2,b/2,?_,?_,?_,?_⟩ <;> dsimp [b,coords] <;> omega

theorem past_variance (k : ℕ) : variance (pastEnergy k) (pastLaw k) =
    ∑i:Fin k,variance (rowEnergy (blockSize i) (blockSize i) (blockSize i)) (rowLaw (blockSize i) (blockSize i) (blockSize i)) := by
  have H:=variance_sum_pi (fun (i:Fin k)=>row_lp (m:=blockSize i) (j:=blockSize i) (l:=blockSize i) (size_pos i) le_rfl)
  unfold pastLaw
  convert H using 2;funext p;simp [pastEnergy,Finset.sum_apply]
theorem total_variance {k j l:ℕ} (hj:j≤blockSize k) :
    variance (information (prefixPdf k j l)) (prefixLaw k j l)=
      variance (pastEnergy k) (pastLaw k)+variance (rowEnergy (blockSize k) j l) (rowLaw (blockSize k) j l) := by
  rw [variance_congr prefix_info,variance_add_const (prefix_lp (l:=l) hj).aestronglyMeasurable]
  exact variance_add_prod (past_lp k) (row_lp (size_pos k) hj)

theorem slope_le_root {m j:ℕ} (hm:0<m) (hj:j≤m) : slope m j ≤ sqrt j := by
  have jn : 0≤(j:ℝ) := by positivity
  have mn : 0<(m:ℝ) := by positivity
  have r:=Real.sqrt_le_sqrt (show (j:ℝ)≤m by exact_mod_cast hj)
  have J:=Real.sq_sqrt jn
  have sr:=sqrt_nonneg (j:ℝ)
  have M:=mul_le_mul_of_nonneg_left r sr
  dsimp [slope,amp];rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)];nlinarith [mul_nonneg sr (sqrt_nonneg (m:ℝ))]

theorem past_error (k:ℕ) :
    |variance (pastEnergy k) (pastLaw k)-(start k:ℝ)/4|≤k*(4*sqrt (start k)+5) := by
  rw [past_variance]
  have size (i:Fin k) : blockSize i≤start k := by
    have h:=start_incr.monotone (show (i:ℕ)+1≤k from i.isLt)
    rw [start_succ] at h;omega
  have S : (start k:ℝ)/4 = ∑i:Fin k, (1+(blockSize i:ℝ)+blockSize i)/4 := by
    rw [start_add, Nat.cast_sum, Finset.sum_div];push_cast;apply Finset.sum_congr rfl;intro i _;ring
  rw [S,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑i:Fin k, |variance (rowEnergy (blockSize i) (blockSize i) (blockSize i)) (rowLaw (blockSize i) (blockSize i) (blockSize i))-
                      (1+(blockSize i:ℝ)+blockSize i)/4| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_i:Fin k, (4*sqrt (start k)+5) := by
      apply Finset.sum_le_sum;intro i _
      have h:=row_var_error (j:=blockSize i) (l:=blockSize i) (size_pos i) le_rfl le_rfl (by omega)
      have S:=(slope_le_root (size_pos i) le_rfl).trans (sqrt_le_sqrt (show (blockSize i:ℝ)≤start k by exact_mod_cast size i))
      linarith
    _=_ := by simp;ring

theorem prefix_error {k j l:ℕ} (hj:j≤blockSize k) (hl:l≤j) (close:j≤l+1) :
    |variance (information (prefixPdf k j l)) (prefixLaw k j l)-(coords k j l:ℝ)/4|≤
      ((k:ℝ)+1)*(4*sqrt (coords k j l)+5) := by
  rw [total_variance hj]
  have q:=row_var_error (size_pos k) hj hl close
  have sp:=slope_le_root (size_pos k) hj
  have S : sqrt (start k:ℝ)≤sqrt (coords k j l) := sqrt_le_sqrt (by exact_mod_cast (show start k≤coords k j l by unfold coords;omega))
  have J : sqrt (j:ℝ)≤sqrt (coords k j l) := sqrt_le_sqrt (by exact_mod_cast (show j≤coords k j l by unfold coords;omega))
  have E : (coords k j l:ℝ)/4=(start k:ℝ)/4+(1+(j:ℝ)+l)/4 := by unfold coords;push_cast;ring
  rw [E,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  nlinarith [past_error k,mul_le_mul_of_nonneg_left S (show 0≤(k:ℝ) by positivity)]

theorem prefix_ratio_bound {k j l:ℕ} (kp:0<k) (hj:j≤blockSize k) (hl:l≤j) (close:j≤l+1) :
    |variance (information (prefixPdf k j l)) (prefixLaw k j l)/(coords k j l:ℝ)-1/4|≤18/k := by
  let N:ℝ:=coords k j l
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have k0 : (0:ℝ)<k := by exact_mod_cast kp
  have big: (k:ℝ)^4≤N := by dsimp [N];exact_mod_cast ((start_big k).trans (show start k≤coords k j l by unfold coords;omega))
  have np : 0<N := by dsimp [N,coords];positivity
  have one : 1≤N := by dsimp [N,coords];exact_mod_cast (show 1≤start k+1+j+l by omega)
  have rt1 : 1≤sqrt N := (Real.le_sqrt (by norm_num) np.le).mpr (by simpa using one)
  have rt2 : (k:ℝ)^2≤sqrt N := (Real.le_sqrt (sq_nonneg _) np.le).mpr (by nlinarith)
  have H:=prefix_error hj hl close
  change |_/N-1/4|≤18/k
  rw [show variance (information (prefixPdf k j l)) (prefixLaw k j l)/N-1/4=
    (variance (information (prefixPdf k j l)) (prefixLaw k j l)-N/4)/N by field_simp <;> ring,
    abs_div,abs_of_pos np,div_le_div_iff₀ np k0]
  calc
    _ ≤ (((k:ℝ)+1)*(4*sqrt N+5))*k := mul_le_mul_of_nonneg_right H k0.le
    _ ≤ (2*(k:ℝ))*(9*sqrt N)*k := by gcongr <;> linarith
    _ = 18*((k:ℝ)^2*sqrt N) := by ring
    _ ≤ 18*(sqrt N*sqrt N) := by gcongr
    _ = 18*N := by rw [Real.mul_self_sqrt np.le]

theorem variance_quarter :
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀k j l,j≤blockSize k→l≤j→j≤l+1→N≤coords k j l→
      |variance (information (prefixPdf k j l)) (prefixLaw k j l)/(coords k j l:ℝ)-1/4|<ε := by
  intro ε he
  obtain ⟨K,hK⟩:=exists_nat_gt (18/ε)
  refine ⟨start (K+1)+1,fun k j l hj hl close hn=>?_⟩
  have upper : coords k j l≤start (k+1) := by unfold coords;rw [start_succ];omega
  have ord : K+1<k+1 := start_incr.lt_iff_lt.mp (by omega)
  have k0 : 0<k := by omega
  apply (prefix_ratio_bound k0 hj hl close).trans_lt
  rw [div_lt_iff₀ (by exact_mod_cast k0 : 0<(k:ℝ))]
  have q := (div_lt_iff₀ he).mp hK
  have kk : (K:ℝ)≤k := by exact_mod_cast (show K≤k by omega)
  nlinarith [mul_le_mul_of_nonneg_right kk he.le]

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal MeasureTheory

/-- Cancellation against a Gaussian identifies the compactly supported component,
which cannot itself be a Gaussian of strictly positive variance. -/
theorem bounded_gaussian_convolution {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r v : ℝ≥0} (rpos : 0<r) (M : ℝ) (bound : ν (Ioi M)=0) :
    ν ∗ gaussianReal 0 v ≠ gaussianReal 0 (r+v) := by
  intro eq
  have both : ν ∗ gaussianReal 0 v = gaussianReal 0 r ∗ gaussianReal 0 v := by
    simpa [gaussianReal_conv_gaussianReal] using eq
  have id : ν=gaussianReal 0 r := by
    apply Measure.ext_of_charFun
    funext t
    have h := congrArg (fun μ : Measure ℝ => charFun μ t) both
    simp only [charFun_conv] at h
    apply mul_right_cancel₀ _ h
    rw [charFun_gaussianReal];exact Complex.exp_ne_zero _
  rw [id] at bound
  have h := gaussianReal_absolutelyContinuous' (0:ℝ) rpos.ne' bound
  simpa using h

def boundedPart (x : ℝ) := (sqrt 2/16)*(x-∫z,z ∂latent)
def boundedLaw := latent.map boundedPart
instance : IsProbabilityMeasure boundedLaw := (Measure.isProbabilityMeasure_map_iff (μ:=latent) (f:=boundedPart) (by unfold boundedPart;fun_prop)).mpr inferInstance

def signalVariance : ℝ≥0 := ⟨latentVariance/128,by positivity [latentVariance_pos]⟩
def gaussianVariance : ℝ≥0 := 1-signalVariance
def limitLaw : ProbabilityMeasure ℝ := ⟨boundedLaw ∗ gaussianReal 0 gaussianVariance,inferInstance⟩

theorem boundedPart_meas : Measurable boundedPart := by unfold boundedPart;fun_prop
theorem boundedLaw_bounded : boundedLaw (Ioi ((sqrt 2/16)*(1-∫z,z ∂latent)))=0 := by
  rw [boundedLaw,Measure.map_apply boundedPart_meas measurableSet_Ioi]
  apply compl_mem_ae_iff.mp
  exact latent_support.mono fun z hz => not_lt_of_ge (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hz.2 _) (by positivity : 0≤sqrt 2/16))

theorem signalVariance_pos : 0<signalVariance := by change 0<latentVariance/128;positivity [latentVariance_pos]
theorem variances_add : signalVariance + gaussianVariance = 1 := by
  apply add_tsub_cancel_of_le
  change latentVariance/128≤1; linarith [latentVariance_le]

theorem limit_nonGaussian : (limitLaw : Measure ℝ)≠gaussianReal 0 1 := by
  rw [←variances_add]
  exact bounded_gaussian_convolution signalVariance_pos _ boundedLaw_bounded

end ProcessInformation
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


end InformationTransport
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

def lawOf {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (x:A→ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure A) x

theorem weak_scale {a : ℕ→ℝ} {b : ℝ} {μ:ℕ→ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (ha : Tendsto a atTop (𝓝 b)) (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun k=>(μ k).map (a k*·)) atTop (𝓝 (ν.map (b*·))) := by
  have scale (x : ℝ) (P : ProbabilityMeasure ℝ) :
      ((diracProba x).prod P).map (fun z : ℝ×ℝ=>z.1*z.2)=P.map (x*·) := by
    apply Subtype.ext
    change ((Measure.dirac x).prod (P:Measure ℝ)).map _=_
    rw [Measure.dirac_prod,Measure.map_map (by fun_prop) (by fun_prop)];rfl
  have h:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ha).prodMk_nhds hμ)
  have g:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_fst.mul continuous_snd)
  change Tendsto (fun k=>((diracProba (a k)).prod (μ k)).map (fun z : ℝ×ℝ=>z.1*z.2)) atTop
    (𝓝 (((diracProba b).prod ν).map (fun z : ℝ×ℝ=>z.1*z.2))) at g
  simpa only [scale] using g

theorem char_sum {ι:Type*} [Fintype ι] (μ:ι→Measure ℝ) [∀i,IsProbabilityMeasure (μ i)]
    (f:ι→ℝ→ℝ) (mf:∀i,Measurable (f i)) (t:ℝ) :
    charFun ((Measure.pi μ).map (fun w=>∑i,f i (w i))) t=∏i,charFun ((μ i).map (f i)) t := by
  classical
  have ms : Measurable (fun w:ι→ℝ=>∑i,f i (w i)) :=
    Finset.measurable_sum _ (fun i _=>(mf i).comp (measurable_pi_apply i))
  let e (y:ℝ) := Complex.exp ((t:ℂ)*(y:ℂ)*Complex.I)
  have me : Measurable e := by unfold e;fun_prop
  simp only [charFun_apply_real]
  change (∫x,e x ∂(Measure.pi μ).map (fun w=>∑i,f i (w i)))=∏i,∫x,e x ∂(μ i).map (f i)
  rw [integral_map ms.aemeasurable me.aestronglyMeasurable]
  simp_rw [integral_map (mf _).aemeasurable me.aestronglyMeasurable]
  simp only [e,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i x=>Complex.exp ((t:ℂ)*(f i x:ℂ)*Complex.I))

def signalFrac := latentVariance/256
def noiseFrac := 1/2-signalFrac
theorem noiseFrac_pos : 0<noiseFrac := by unfold noiseFrac signalFrac;linarith [latentVariance_le]

theorem quota_end {m:ℕ} (hm:0<m) : quota m m=m*noiseFrac := by
  unfold quota slope noiseFrac signalFrac
  have A := amp_sq hm
  nlinarith [congrArg (fun t:ℝ=>latentVariance*m*t) A]

theorem count_ratio : Tendsto (fun m:ℕ=>(count m m:ℝ)/m) atTop (𝓝 noiseFrac) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun m:ℕ => noiseFrac-1/m) (h:=fun m:ℕ=>noiseFrac+1/m)
  · simpa using (tendsto_const_nhds (x:=noiseFrac)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  · simpa using (tendsto_const_nhds (x:=noiseFrac)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  all_goals filter_upwards [eventually_gt_atTop 0] with m hm
  all_goals have H:=abs_le.mp (quota_error (m:=m) le_rfl);rw [quota_end hm] at H
  all_goals have M : 0<(m:ℝ) := by exact_mod_cast hm
  · rw [le_div_iff₀ M];rw [sub_mul,div_mul_cancel₀ _ M.ne'];nlinarith [H.1]
  · rw [div_le_iff₀ M];rw [add_mul,div_mul_cancel₀ _ M.ne'];nlinarith [H.2]

theorem count_grows : Tendsto (fun m=>count m m) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  have Q : Tendsto (fun m:ℕ=>(count m m:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (half_pos noiseFrac_pos))
    filter_upwards [count_ratio.eventually (eventually_gt_nhds (half_lt_self noiseFrac_pos)),eventually_gt_atTop 0] with m hm pos
    have P : 0<(m:ℝ) := by exact_mod_cast pos
    simpa only [Function.comp_apply,mul_comm] using ((lt_div_iff₀ P).mp hm).le
  exact tendsto_atTop.mpr fun k=> (Q.eventually_ge_atTop (k:ℝ)).mono fun m h=>by exact_mod_cast h

def residue (m i : ℕ) (w : ℝ) := if active m i then w-1 else 0
theorem residue_meas (m i:ℕ) : Measurable (residue m i) := by unfold residue;by_cases h:active m i <;> simp [h] <;> fun_prop
def noiseStd (m:ℕ) := lawOf (noises m m) (fun w=>(sqrt (count m m))⁻¹*∑i:Fin m,residue m i (w i))
def centeredExp := expLaw.map (fun x : ℝ=>x-1)
def gaussianUnit : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

theorem noise_std_char (m:ℕ) (t:ℝ) :
    charFun (noiseStd m : Measure ℝ) t = (charFun centeredExp ((sqrt (count m m))⁻¹*t))^(count m m) := by
  classical
  let s := (sqrt (count m m))⁻¹*t
  change charFun ((noises m m).map _) t=_
  have ms : Measurable (fun w:Fin m→ℝ=>∑i:Fin m,residue m i (w i)) :=
    Finset.measurable_sum _ fun i _=>(residue_meas m i).comp (measurable_pi_apply i)
  rw [charFun_map_mul_comp ms.aemeasurable,
    noises,char_sum (fun (i:Fin m)=>noiseLaw m i) (fun i=>residue m i) (fun i=>residue_meas m i)]
  have single (i:Fin m) : charFun ((noiseLaw m i).map (residue m i)) s=(charFun centeredExp s)^(if active m i then 1 else 0 : ℕ) := by
    by_cases h:active m i
    · rw [show residue m i=(fun x:ℝ=>x-1) by funext;simp [residue,h]];simp [noiseLaw,h,centeredExp]
    · rw [show residue m i=(fun _:ℝ=>0) by funext;simp [residue,h]];simp [noiseLaw,h,charFun_dirac]
  change (∏i:Fin m,charFun ((noiseLaw m i).map (residue m i)) s)=_
  simp_rw [single,Finset.prod_pow_eq_pow_sum]
  congr 1;rw [Fin.sum_univ_eq_sum_range (fun i=>if active m i then (1:ℕ) else 0)];exact count_eq_sum le_rfl

theorem noise_std_CLT : Tendsto noiseStd atTop (𝓝 gaussianUnit) := by
  have M : (∫x,x-1 ∂expLaw)=0 := by rw [integral_sub (f:=fun x:ℝ=>x) (g:=fun _:ℝ=>1) (exp_stats.1.integrable (by norm_num)) (integrable_const _)];rw [exp_stats.2.1];simp
  have V := variance_sub_const (μ:=expLaw) measurable_id.aestronglyMeasurable 1
  have lp : MemLp (fun x : ℝ=>x-1) 2 expLaw := exp_stats.1.sub (memLp_const _)
  have vv : variance (fun x:ℝ=>x-1) expLaw=1 := V.trans exp_stats.2.2
  rw [variance_eq_sub lp] at vv
  change (∫x,(x-1)^2 ∂expLaw)-(∫x,x-1 ∂expLaw)^2=1 at vv
  simp only [M,zero_pow (by decide : 2≠0),sub_zero] at vv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr;intro t
  simp_rw [noise_std_char]
  have h:=tendsto_charFun_inv_sqrt_mul_pow (P:=expLaw) (X:=fun x:ℝ=>x-1) (by fun_prop) M vv t
  simpa [gaussianUnit,centeredExp,charFun_gaussianReal,neg_div,Function.comp_def] using h.comp count_grows

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

def stretch (m:ℕ) := sqrt 2/sqrt m
def signal (m:ℕ) (z:ℝ) := stretch m*(energy m m z-∫x,energy m m x ∂latent)
def signalLaw (m:ℕ) := lawOf latent (signal m)
def noise (m:ℕ) (w:Fin m→ℝ) := stretch m*(noiseSum m w-count m m)
def gaussianLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 gaussianVariance,inferInstance⟩
theorem stretch_pos {m:ℕ} (hm:0<m) : 0<stretch m := by unfold stretch;positivity
theorem stretch_zero : Tendsto stretch atTop (𝓝 0) := by
  have h:=Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold stretch
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul (sqrt 2)
theorem scaled_slope {m:ℕ} (hm:0<m) : stretch m*slope m m=sqrt 2/16 := by
  dsimp [stretch,slope,amp];have M:0<sqrt (m:ℝ):=by positivity
  field_simp; nlinarith [Real.sq_sqrt (show 0≤(m:ℝ) by positivity)]

theorem signal_clt : Tendsto signalLaw atTop (𝓝 (lawOf latent boundedPart)) := by
  apply (tendstoInDistribution_of_ae_tendsto (μ':=latent) (l:=atTop) (Z:=boundedPart) (X:=signal) (fun m=>
    (measurable_const.mul ((energy_meas m m).sub_const _)).aemeasurable) boundedPart_meas.aemeasurable _).tendsto
  filter_upwards [latent_support] with z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ (by simpa using stretch_zero.mul_const 2)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp:=stretch_pos hm
  let a:=slope m m
  have i:=energy_lp hm le_rfl
  have g : Integrable (fun t:ℝ=>a*t) latent := (latent_lp.integrable (by norm_num)).const_mul _
  have A : |(∫ t,energy m m t ∂latent)-a*(∫t,t ∂latent)|≤1 := by
    rw [←integral_const_mul,←integral_sub (i.integrable (by norm_num)) g]
    exact mean_abs_le ((energy_meas ..).sub (measurable_const.mul measurable_id)) (latent_support.mono fun _ h=>energy_approx hm le_rfl h)
  rw [Real.dist_eq]
  have eq : signal m z-boundedPart z=stretch m*((energy m m z-a*z)-((∫t,energy m m t ∂latent)-a*(∫t,t ∂latent))) := by
    unfold signal boundedPart;rw [←scaled_slope hm];dsimp [a];ring
  rw [eq,abs_mul,abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (abs_sub _ _).trans (by linarith [energy_approx (j:=m) hm le_rfl hz])

theorem sum_residue (m:ℕ) (w:Fin m→ℝ) : (∑i:Fin m,residue m i (w i))=noiseSum m w-count m m := by
  rw [←count_fin (m:=m) le_rfl,noiseSum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _;by_cases h:active m i <;> simp [residue,noiseEnergy,h]

theorem noise_clt : Tendsto (fun m=>lawOf (noises m m) (noise m)) atTop (𝓝 gaussianLaw) := by
  let b (m:ℕ) := sqrt (2*((count m m:ℝ)/m))
  let B:=sqrt (2*noiseFrac)
  have bconv : Tendsto b atTop (𝓝 B) := by
    simpa [b,B,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (count_ratio.const_mul 2)
  have h:=weak_scale bconv noise_std_CLT
  have gl : gaussianUnit.map (B*·)=gaussianLaw := by
    apply Subtype.ext
    change (gaussianReal 0 1).map _=gaussianReal 0 gaussianVariance
    rw [gaussianReal_map_const_mul];congr 1
    · ring
    · apply NNReal.eq
      change B^2*1=(gaussianVariance:ℝ)
      rw [mul_one,show B^2=2*noiseFrac from Real.sq_sqrt (mul_nonneg (by norm_num) noiseFrac_pos.le)]
      have vv:=congrArg (fun t:ℝ≥0=>(t:ℝ)) variances_add
      change latentVariance/128+(gaussianVariance:ℝ)=1 at vv
      unfold noiseFrac signalFrac;linarith
  rw [gl] at h
  apply h.congr' 
  filter_upwards [eventually_gt_atTop 0,count_grows.eventually_gt_atTop 0] with m hm hn
  apply Subtype.ext
  change ((noises m m).map _).map _=(noises m m).map _
  have mf : Measurable (fun w:Fin m→ℝ =>(sqrt (count m m))⁻¹*∑i:Fin m,residue m i (w i)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _=>(residue_meas m i).comp (measurable_pi_apply i))
  rw [Measure.map_map (measurable_const_mul _) mf]
  congr 1;funext w
  dsimp [noise,Function.comp_def, b, stretch];rw [sum_residue,Real.sqrt_mul (by norm_num),Real.sqrt_div (by positivity)]
  have p : sqrt (count m m:ℝ)≠0 := by positivity
  by_cases z:sqrt (m:ℝ)=0
  · simp [z]
  · field_simp

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

def rowScaled (m:ℕ) := lawOf (rowLaw m m m) (fun p=>stretch m*(rowEnergy m m m p-∫t,rowEnergy m m m t ∂rowLaw m m m))

theorem row_clt : Tendsto rowScaled atTop (𝓝 limitLaw) := by
  have h:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (signal_clt.prodMk_nhds noise_clt)
  have g:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_fst.add continuous_snd)
  change Tendsto (fun m=>((signalLaw m).prod (lawOf (noises m m) (noise m))).map (fun z:ℝ×ℝ=>z.1+z.2)) atTop (𝓝 limitLaw) at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply Subtype.ext
  change ((latent.map (signal m)).prod ((noises m m).map (noise m))).map _=(rowLaw m m m).map _
  have sn:Measurable (signal m) := measurable_const.mul ((energy_meas ..).sub_const _)
  have ns:Measurable (noise m) := measurable_const.mul ((noise_sum_meas ..).sub_const _)
  have ma : Measurable (fun p:ℝ×ℝ=>p.1+p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_prod_map _ _ sn ns,Measure.map_map ma (sn.prodMap ns),
      ←(summary_pres m m m).map_eq,Measure.map_map (ma.comp (sn.prodMap ns)) (summary_pres m m m).measurable]
  rw [row_mean hm le_rfl le_rfl]
  congr 1;funext p;dsimp [rowEnergy,signal,noise,summary,Function.comp_def];ring

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations InformationTransport
open scoped Topology ENNReal NNReal MeasureTheory

theorem size_grows : Tendsto blockSize atTop atTop := tendsto_atTop_mono (fun k=>by
  dsimp [blockSize];exact (start_ge k).trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 4≠0) (start k+1)))) tendsto_id

def centeredPast (k:ℕ) (p:Past k) := pastEnergy k p-∫z,pastEnergy k z ∂pastLaw k
def centeredLast (m:ℕ) (p:Row m m) := rowEnergy m m m p-∫z,rowEnergy m m m z ∂rowLaw m m m
def centeredEnd (k:ℕ) (p:Prefix k (blockSize k) (blockSize k)) := centeredPast k p.1+centeredLast (blockSize k) p.2
def endLaw (k:ℕ) := lawOf (prefixLaw k (blockSize k) (blockSize k)) (fun p=>stretch (blockSize k)*centeredEnd k p)
def endVar (k:ℕ) := variance (information (prefixPdf k (blockSize k) (blockSize k))) (prefixLaw k (blockSize k) (blockSize k))

theorem past_measE (k:ℕ) : Measurable (pastEnergy k) := Finset.measurable_sum _ fun i _=>(row_energy_meas ..).comp (measurable_pi_apply i)
theorem centeredPast_meas (k:ℕ) : Measurable (centeredPast k) := (past_measE _).sub_const _
theorem centeredLast_meas (m:ℕ) : Measurable (centeredLast m) := (row_energy_meas ..).sub_const _
theorem centeredEnd_meas (k:ℕ) : Measurable (centeredEnd k) := ((centeredPast_meas k).comp measurable_fst).add ((centeredLast_meas _).comp measurable_snd)

theorem past_root (k:ℕ) : sqrt (variance (pastEnergy k) (pastLaw k)) ≤ 4*((start k:ℝ)+1) := by
  apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
  have E:=(abs_le.mp (past_error k)).2
  have a : (k:ℝ)≤start k := by exact_mod_cast start_ge k
  have root:sqrt (start k:ℝ)≤(start k:ℝ)+1 := (sqrt_le_iff).mpr ⟨by positivity,by nlinarith [sq_nonneg (start k:ℝ)]⟩
  have B:=mul_le_mul_of_nonneg_left root (show 0≤(k:ℝ) by positivity)
  have C:=mul_le_mul_of_nonneg_right a (show 0≤(start k:ℝ)+1 by positivity)
  nlinarith [sq_nonneg (start k:ℝ)]

theorem sqrt_size (k:ℕ) : sqrt (blockSize k:ℝ)=((start k:ℝ)+1)^2 := by
  dsimp [blockSize];push_cast;rw [show ((start k:ℝ)+1)^4=(((start k:ℝ)+1)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem prior_gap (k:ℕ) {f : ℝ→ℝ} {L : ℝ≥0} (lip:LipschitzWith L f) {C:ℝ} (cap:∀x y,dist (f x) (f y)≤C) :
    |(∫z,f z ∂(rowScaled (blockSize k):Measure ℝ))-(∫z,f z ∂(endLaw k:Measure ℝ))|
      ≤(L:ℝ)*(4*sqrt 2)/((start k:ℝ)+1) := by
  let m:=blockSize k
  let μ:=prefixLaw k m m
  let a:=stretch m
  let x := fun p:Prefix k m m=>centeredLast m p.2
  let y := centeredEnd k
  have hm:=size_pos k
  have mx:Measurable x := (centeredLast_meas m).comp measurable_snd
  have my:Measurable y := centeredEnd_meas k
  have sub (p) : y p-x p=centeredPast k p.1 := by dsimp [y,x,centeredEnd];ring
  have lp:MemLp (centeredPast k) 2 (pastLaw k) := (past_lp k).sub (memLp_const _)
  have cost : Integrable (fun p=>(y p-x p)^2) μ := by simp_rw [sub];exact (lp.comp_fst _).integrable_sq
  have eg := integral_gap (m:=μ) lip cap a (stretch_pos hm).le mx my cost
  have amount : (∫p,(y p-x p)^2 ∂μ)=variance (pastEnergy k) (pastLaw k) := by
    simp_rw [sub];change (∫p:Prefix k m m,(centeredPast k p.1)^2 ∂(pastLaw k).prod (rowLaw m m m))=_
    rw [integral_fun_fst (fun u=>(centeredPast k u)^2),variance_eq_integral (past_measE k).aemeasurable];simp [centeredPast]
  rw [amount] at eg
  have fM : Measurable f := lip.continuous.measurable
  have re : (∫z,f z ∂(rowScaled m:Measure ℝ))=∫p,f (a*x p) ∂μ := by
    change (∫z,f z ∂(rowLaw m m m).map (fun q=>a*centeredLast m q)) = _
    have ma : Measurable (fun q=>a*centeredLast m q) := measurable_const.mul (centeredLast_meas m)
    rw [integral_map ma.aemeasurable fM.aestronglyMeasurable]
    symm;exact push_integral (measurePreserving_snd (μ:=pastLaw k) (ν:=rowLaw m m m)) (fM.comp (measurable_const.mul (centeredLast_meas m)))
  have en : (∫z,f z ∂(endLaw k:Measure ℝ))=∫p,f (a*y p) ∂μ :=
    integral_map (measurable_const.mul my).aemeasurable fM.aestronglyMeasurable
  change |(∫z,f z ∂(rowScaled m:Measure ℝ))-(∫z,f z ∂(endLaw k:Measure ℝ))|≤_
  rw [re,en]
  apply eg.trans
  calc
    _≤L*a*(4*((start k:ℝ)+1)) := mul_le_mul_of_nonneg_left (past_root k) (mul_nonneg L.coe_nonneg (stretch_pos hm).le)
    _=_ := by dsimp [a,m,stretch];rw [sqrt_size];field_simp <;> ring

theorem end_CLT : Tendsto endLaw atTop (𝓝 limitLaw) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,cap⟩ ⟨L,lip⟩
  have last:=tendsto_iff_forall_lipschitz_integral_tendsto.mp (row_clt.comp size_grows) f ⟨C,cap⟩ ⟨L,lip⟩
  have vanish : Tendsto (fun k=>(L:ℝ)*(4*sqrt 2)/((start k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp start_unbounded).const_mul ((L:ℝ)*(4*sqrt 2))
  have error : Tendsto (fun k=>(∫z,f z ∂(rowScaled (blockSize k):Measure ℝ))-(∫z,f z ∂(endLaw k:Measure ℝ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k=>by simpa [Real.norm_eq_abs] using prior_gap k lip cap) vanish
  simpa [Function.comp_def] using last.sub error

theorem endpoint_variance_ratio : Tendsto (fun k=>endVar k/blockSize k) atTop (𝓝 (1/2)) := by
  let C (k:ℕ):ℝ:=coords k (blockSize k) (blockSize k)
  have p (k) : 0<C k := by dsimp [C,coords];positivity
  have conv : Tendsto (fun k=>endVar k/C k) atTop (𝓝 (1/4)) := by
    apply Metric.tendsto_nhds.mpr;intro ε he
    obtain ⟨N,hN⟩:=variance_quarter ε he
    filter_upwards [start_unbounded.eventually_ge_atTop N] with k hk
    exact hN k _ _ le_rfl le_rfl (by omega) (le_trans hk (by unfold coords;omega))
  have grow : Tendsto (fun k=>(1:ℝ)/blockSize k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp size_grows
  have pos (k):0<(blockSize k:ℝ) := by exact_mod_cast size_pos k
  have clock : Tendsto (fun k=>C k/blockSize k) atTop (𝓝 2) := by
    have H := (prev_negligible.add grow).add (tendsto_const_nhds (x:=(2:ℝ)))
    have H' : Tendsto (fun k=>(start k:ℝ)/blockSize k+1/blockSize k+2) atTop (𝓝 2) := by simpa using H
    apply H'.congr';filter_upwards with k
    dsimp [C,coords];push_cast;field_simp [(pos k).ne'];ring
  have H:=conv.mul clock
  convert H using 1
  · funext k;field_simp [(p k).ne']
  · norm_num

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

theorem boundedLaw_variance : variance id boundedLaw=latentVariance/128 := by
  rw [boundedLaw,variance_id_map boundedPart_meas.aemeasurable]
  unfold boundedPart
  rw [variance_const_mul,variance_sub_const (X:=fun x:ℝ=>x) measurable_id.aestronglyMeasurable]
  rw [div_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))];unfold latentVariance;ring <;> rfl

theorem boundedLaw_compact : ∃C:ℝ,∀ᵐu ∂boundedLaw,|u|≤C := by
  refine ⟨sqrt 2/16*(1+|∫z,z ∂latent|),?_⟩
  rw [boundedLaw,ae_map_iff boundedPart_meas.aemeasurable (measurableSet_le (show Measurable (fun x:ℝ=>|x|) from continuous_abs.measurable) measurable_const)]
  filter_upwards [latent_support] with z hz
  unfold boundedPart;rw [abs_mul,abs_of_nonneg (by positivity : 0≤sqrt 2/16)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [abs_le.mpr hz])) (by positivity)

theorem gaussianVariance_pos : 0<gaussianVariance := by
  change 0<1-signalVariance
  apply tsub_pos_of_lt
  change latentVariance/128<1;linarith [latentVariance_le]

theorem boundedLaw_mean : (∫u,u ∂boundedLaw)=0 := by
  rw [boundedLaw,integral_map (f:=fun x:ℝ=>x) boundedPart_meas.aemeasurable measurable_id.aestronglyMeasurable]
  unfold boundedPart
  rw [integral_const_mul,integral_sub (f:=fun x:ℝ=>x) (g:=fun _:ℝ=>∫z,z ∂latent) (latent_lp.integrable (by norm_num)) (integrable_const _)];simp

theorem boundedLaw_lp : MemLp id 2 boundedLaw := by
  obtain ⟨C,hC⟩:=boundedLaw_compact
  exact MemLp.of_bound measurable_id.aestronglyMeasurable C hC

theorem limit_moments : (∫u,u ∂(limitLaw:Measure ℝ))=0 ∧ variance id (limitLaw:Measure ℝ)=1 := by
  let γ:=gaussianReal 0 gaussianVariance
  have lp : MemLp id 2 γ:=memLp_id_gaussianReal' 2 (by norm_num)
  have ma : Measurable (fun p:ℝ×ℝ=>p.1+p.2) := measurable_fst.add measurable_snd
  change (∫u,u ∂(boundedLaw.prod γ).map (fun p:ℝ×ℝ=>p.1+p.2))=0 ∧ _ 
  constructor
  · rw [integral_map (f:=fun x:ℝ=>x) ma.aemeasurable measurable_id.aestronglyMeasurable,
      integral_add (f:=fun p:ℝ×ℝ=>p.1) (g:=fun p:ℝ×ℝ=>p.2) ((boundedLaw_lp.integrable (by norm_num)).comp_fst γ) ((lp.integrable (by norm_num)).comp_snd boundedLaw),
      integral_fun_fst (fun x:ℝ=>x),integral_fun_snd (fun x:ℝ=>x),boundedLaw_mean];simp [γ]
  · change variance id ((boundedLaw.prod γ).map (fun p:ℝ×ℝ=>p.1+p.2))=1
    rw [variance_id_map ma.aemeasurable]
    change variance (fun p:ℝ×ℝ=>id p.1+id p.2) (boundedLaw.prod γ)=1
    rw [variance_add_prod boundedLaw_lp lp,boundedLaw_variance,variance_id_gaussianReal]
    exact congrArg (fun t:ℝ≥0=>(t:ℝ)) variances_add

theorem limit_not_gaussian (a:ℝ) (v:ℝ≥0) : (limitLaw:Measure ℝ)≠gaussianReal a v := by
  intro e
  obtain ⟨hm,hv⟩:=limit_moments
  rw [e,integral_id_gaussianReal] at hm
  rw [e,variance_id_gaussianReal] at hv
  have vv:v=1:=by exact_mod_cast hv
  exact limit_nonGaussian (by simpa [hm,vv] using e)

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

theorem prefix_centered {k j l : ℕ} (hj:j≤blockSize k) :
    ∀ᵐp ∂prefixLaw k j l, information (prefixPdf k j l) p -
      ∫u,information (prefixPdf k j l) u ∂prefixLaw k j l =
      prefixEnergy k j l p-∫u,prefixEnergy k j l u ∂prefixLaw k j l := by
  have mean := integral_congr_ae (prefix_info (k:=k) (j:=j) (l:=l))
  rw [integral_add ((prefix_lp hj).integrable (by norm_num)) (integrable_const _),integral_const] at mean
  simp only [probReal_univ,one_smul] at mean
  filter_upwards [prefix_info (k:=k) (j:=j) (l:=l)] with p hp;rw [hp,mean];ring

theorem actual_end_centered (k:ℕ) :
    ∀ᵐp ∂prefixLaw k (blockSize k) (blockSize k),
      information (prefixPdf k (blockSize k) (blockSize k)) p -
      ∫u,information (prefixPdf k (blockSize k) (blockSize k)) u ∂prefixLaw k (blockSize k) (blockSize k)=centeredEnd k p := by
  let m:=blockSize k
  have A:Integrable (pastEnergy k) (pastLaw k):=(past_lp k).integrable (by norm_num)
  have B:Integrable (rowEnergy m m m) (rowLaw m m m):=(row_lp (size_pos k) le_rfl).integrable (by norm_num)
  filter_upwards [prefix_centered (k:=k) (l:=m) le_rfl] with p hp;rw [hp]
  change pastEnergy k p.1+rowEnergy m m m p.2-(∫u,pastEnergy k u.1+rowEnergy m m m u.2 ∂(pastLaw k).prod (rowLaw m m m))=_
  rw [integral_add (A.comp_fst _) (B.comp_snd _),integral_fun_fst (pastEnergy k),integral_fun_snd (rowEnergy m m m)]
  simp [centeredEnd,centeredPast,centeredLast,m];ring

def actualEndLaw (k:ℕ) :=
  lawOf (prefixLaw k (blockSize k) (blockSize k)) (standardized (prefixPdf k (blockSize k) (blockSize k)))

theorem process_endpoint_clt : Tendsto actualEndLaw atTop (𝓝 limitLaw) := by
  let m:=blockSize
  let a (k:ℕ):= (sqrt (2*(endVar k/m k)))⁻¹
  have rt:Tendsto (fun k=>sqrt (2*(endVar k/m k))) atTop (𝓝 (sqrt (2*(1/2)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (endpoint_variance_ratio.const_mul 2)
  have ac:Tendsto a atTop (𝓝 1) := by simpa [a] using rt.inv₀ (by norm_num)
  have H:=weak_scale ac end_CLT
  have ident : limitLaw.map ((1:ℝ)*·)=limitLaw := by apply Subtype.ext;simpa using (Measure.map_id (μ:=(limitLaw:Measure ℝ)))
  rw [ident] at H
  apply H.congr'
  filter_upwards [endpoint_variance_ratio.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1/2))] with k pos
  let Q:=prefixLaw k (m k) (m k)
  let Φ:=prefixPdf k (m k) (m k)
  have mp:0<(m k:ℝ):=by exact_mod_cast size_pos k
  have vp:0<endVar k:=(div_pos_iff_of_pos_right mp).mp pos
  have factor : a k*stretch (m k)=(sqrt (endVar k))⁻¹ := by
    dsimp [a,stretch];rw [Real.sqrt_mul (by norm_num),Real.sqrt_div vp.le]
    field_simp [ne_of_gt (sqrt_pos.mpr mp),ne_of_gt (sqrt_pos.mpr vp)]
  apply Subtype.ext
  change (Q.map (fun p=>stretch (m k)*centeredEnd k p)).map (a k*·)=Q.map (standardized Φ)
  have ms : Measurable (fun p=>stretch (m k)*centeredEnd k p) := measurable_const.mul (centeredEnd_meas k)
  rw [Measure.map_map (measurable_const_mul _) ms]
  apply Measure.map_congr
  have dens : densityMeasure Φ=Q := (prefix_density ..).symm
  filter_upwards [actual_end_centered k] with p hp
  change a k*(stretch (m k)*centeredEnd k p)=(information Φ p-∫u,information Φ u ∂densityMeasure Φ)/sqrt (variance (information Φ) (densityMeasure Φ))
  rw [dens,hp,←mul_assoc,factor,inv_mul_eq_div]
  rfl

end ProcessInformation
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
namespace ProcessInformation
open MeasureTheory Real Set InformationFluctuations
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def MulConcave (p:E→ℝ) : Prop := ∀ (x y:E) (a b:ℝ),0<a→0<b→a+b=1→(p x)^a*(p y)^b≤p (a • x+b • y)

theorem mulConcave_of_log {p:E→ℝ} (nn:∀x,0≤p x) (lc:LogDensity p) : MulConcave p := by
  intro x y a b ha hb hab
  rcases (nn x).eq_or_lt with zero|px
  · simp [←zero,Real.zero_rpow ha.ne',nn]
  rcases (nn y).eq_or_lt with zero|py
  · simp [←zero,Real.zero_rpow hb.ne',nn]
  have pz : 0<p (a • x+b • y) := lc.1 px py ha.le hb.le hab
  have H := lc.2 px py ha.le hb.le hab
  change -(log (p (a • x+b • y)))≤a*(-log (p x))+b*(-log (p y)) at H
  apply (Real.log_le_log_iff (mul_pos (rpow_pos_of_pos px _) (rpow_pos_of_pos py _)) pz).mp
  rw [Real.log_mul (rpow_pos_of_pos px _).ne' (rpow_pos_of_pos py _).ne',Real.log_rpow px,Real.log_rpow py];linarith

theorem log_of_mulConcave {p:E→ℝ} (nn:∀x,0≤p x) (lc:MulConcave p) : LogDensity p := by
  have cv : Convex ℝ {x|0<p x} := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with e|ap
    · rw [←e,zero_add] at hab;simpa [←e,hab] using hy
    rcases hb.eq_or_lt with e|bp
    · rw [←e,add_zero] at hab;simpa [←e,hab] using hx
    exact lt_of_lt_of_le (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (lc x y a b ap bp hab)
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with e|ap
  · rw [←e,zero_add] at hab;simp [←e,hab]
  rcases hb.eq_or_lt with e|bp
  · rw [←e,add_zero] at hab;simp [←e,hab]
  have H := Real.log_le_log (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (lc x y a b ap bp hab)
  rw [Real.log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',Real.log_rpow hx,Real.log_rpow hy] at H
  change -(log (p (a • x+b • y)))≤a*(-log (p x))+b*(-log (p y));linarith

/-- Integrating a compactly supported coordinate of a log-concave density preserves log-concavity. -/
theorem dropCoordinate {p:ℝ×E→ℝ} (nn:∀x,0≤p x) (lc:LogDensity p)
    (int:∀y,Integrable (fun z=>p (z,y))) (support:∀z y,0<p (z,y)→z∈Icc (-1) 1) :
    LogDensity (fun y=>∫z,p (z,y)) := by
  have C:=mulConcave_of_log nn lc
  apply log_of_mulConcave (fun _=>integral_nonneg fun _=>nn _)
  intro x y a b ha hb hab
  have slice (u:E) : RadiusSections.ConcaveDensity (fun z=>p (z,u)) := by
    intro s t c d cp dp cd
    have H:=C (s,u) (t,u) c d cp dp cd
    change p (s,u)^c*p (t,u)^d≤p (c*s+d*t,c • u+d • u) at H
    rwa [←add_smul,cd,one_smul] at H
  apply RadiusSections.prekopa (fun _=>nn _) (fun _=>nn _) (fun _=>nn _) (int x) (int y) (int _) (slice x) (slice y)
    ⟨-1,fun _ hz=>(support _ x hz).1⟩ ⟨1,fun _ hz=>(support _ x hz).2⟩
    ⟨-1,fun _ hz=>(support _ y hz).1⟩ ⟨1,fun _ hz=>(support _ y hz).2⟩ ha hb hab
  intro s t;exact C (s,x) (t,y) a b ha hb hab

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

theorem distinct_coords {A I : Type*} [MeasurableSpace A] [Fintype I]
    (μ : ℕ→Measure A) [∀i,IsProbabilityMeasure (μ i)] (g:I→ℕ) (inc:Function.Injective g) :
    MeasurePreserving (fun x : ℕ→A => fun i:I=>x (g i)) (Measure.infinitePi μ) (Measure.pi fun i:I=>μ (g i)) := by
  classical
  let S:=Finset.univ.image g
  let f:I→S:=fun i=>⟨g i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let e:I≃S:=Equiv.ofBijective f ⟨fun _ _ h=>inc (congrArg Subtype.val h),fun s=>by
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp s.2;exact ⟨i,Subtype.ext hi⟩⟩
  have E (t:S) : g (e.symm t)=t := congrArg Subtype.val (e.apply_symm_apply t)
  have R:=measurePreserving_piCongrLeft (fun i:I=>μ (g i)) e.symm
  simp_rw [E] at R
  have P:MeasurePreserving S.restrict (Measure.infinitePi μ) (Measure.pi fun i:S=>μ i) :=
    ⟨measurable_restrict _,Measure.infinitePi_map_restrict μ⟩
  convert R.comp P using 1
  funext x i;simp [Function.comp_def,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,Finset.restrict,e,f] <;> rfl

def uniformSeeds := Measure.infinitePi (fun _ : ℕ=>unitLaw)
instance : IsProbabilityMeasure uniformSeeds := by unfold uniformSeeds;infer_instance
def ys {j:ℕ} (m:ℕ) (g:Fin j→ℕ) (p:ℝ×(ℕ→ℝ)) := (p.1,fun i => safeWidth m p.1*p.2 (g i))
def Ylaw (m j:ℕ) := (latent.prod uniformSeeds).map (ys m (fun i:Fin j=>(i:ℕ)))
theorem ys_law {m j:ℕ} (g:Fin j→ℕ) (hg:Function.Injective g) :
    (latent.prod uniformSeeds).map (ys m g)=Ylaw m j := by
  let B:=fun p:ℝ×(Fin j→ℝ)=>(p.1,fun i=>safeWidth m p.1*p.2 i)
  have mB:Measurable B := by unfold B safeWidth;fun_prop
  have P:=(MeasurePreserving.id latent).prod (distinct_coords (fun _=>unitLaw) g hg)
  have Q:=(MeasurePreserving.id latent).prod (fin_coords (fun _=>unitLaw) j)
  have F:=congrArg (fun ν=>Measure.map B ν) (P.map_eq.trans Q.map_eq.symm)
  rw [Measure.map_map mB P.measurable,Measure.map_map mB Q.measurable] at F;exact F

theorem raw_probability_density (m j:ℕ) : Ylaw m j=densityMeasure (rawPdf m j) := by
  let V:=Measure.pi fun i:Fin 0=>noiseLaw m i
  have RV : rowLaw m j 0=(Ylaw m j).prod V := by
    have h1:MeasurePreserving (ys m (fun (i:Fin j)=>(i:ℕ))) (latent.prod uniformSeeds) (Ylaw m j) := ⟨by unfold ys safeWidth;fun_prop,rfl⟩
    exact (h1.prod (fin_coords (noiseLaw m) 0)).map_eq
  have h := congrArg (Measure.map (Prod.fst : Row j 0→_)) (row_density m j 0)
  rw [RV,measurePreserving_fst.map_eq] at h
  have f0 : (fun _ : Fin 0→ℝ=>(1:ℝ))=(fun p=>∏i:Fin 0,noisePdf m i (p i)) := by funext; simp
  have mV : V=densityMeasure (fun _ : Fin 0→ℝ=>1) := by
    rw [f0];dsimp [V];simp_rw [noise_density]
    letI (i:Fin 0) : IsProbabilityMeasure (densityMeasure (noisePdf m i)) := i.elim0
    exact dens_pi _ (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0)
  rw [h]
  have df : densityMeasure (rowPdf m j 0)=(densityMeasure (rawPdf m j)).prod V := by
    rw [mV];convert (dens_prod (A:=ℝ×(Fin j→ℝ)) (B:=Fin 0→ℝ) (raw_meas m j) (measurable_const (a:=(1:ℝ))) (raw_nn m j)).symm using 2
    funext p;simp [rowPdf]
  rw [df,measurePreserving_fst.map_eq]

theorem raw_shape {m j:ℕ} (hm:0<m) (hj:j≤m) : LogDensity (rawPdf m j) := by
  let f:ℝ×(Fin j→ℝ)→Row j 0:=fun p=>(p,0)
  have form (p) : rowPdf m j 0 (f p)=rawPdf m j p := by simp [rowPdf,f]
  have lc:=row_shape (l:=0) hm hj
  have line (x y) (a b:ℝ) : f (a • x+b • y)=a • f x + b • f y := by simp [f]
  constructor
  · intro x hx y hy a b ha hb hab
    have H:=lc.1 (x:=f x) (y:=f y) (by simpa [form] using hx) (by simpa [form] using hy) ha hb hab
    change 0<rowPdf m j 0 _ at H; rwa [←line,form] at H
  · intro x hx y hy a b ha hb hab
    have H:=lc.2 (x:=f x) (y:=f y) (by simpa [form] using hx) (by simpa [form] using hy) ha hb hab
    simpa [information,←line,form] using H

theorem raw_slice_integrable (m j:ℕ) (y:Fin j→ℝ) :
    Integrable (fun z=>rawPdf m j (z,y)) := by
  let C:ℝ:=(1/massOf latentWeight)*2^j
  have hC:0≤C:=by dsimp [C];positivity [weight_pos]
  have major: Integrable (trunc.indicator (fun _ :ℝ=>C)) :=
    (continuousOn_const.integrableOn_compact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).integrable_indicator measurableSet_Icc
  apply major.mono' ((raw_meas m j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards with z
  change ‖rawPdf m j (z,y)‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (raw_nn m j (z,y))]
  by_cases hz:z∈trunc
  · rw [indicator_of_mem hz];unfold rawPdf
    have p : normalizedDensity latentWeight z≤1/massOf latentWeight := by
      simp only [normalizedDensity,latentWeight,indicator_of_mem hz];apply div_le_div_of_nonneg_right _ weight_pos.le;exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have u (i:Fin j) : uniformPdf (safeWidth m z) (y i)≤2 := by
      by_cases hy:y i∈Icc 0 (safeWidth m z)
      · simp [uniformPdf,hy];apply (inv_le_comm₀ (safe_pos ..) (by norm_num)).mpr;simpa [safeWidth,one_div] using (le_max_left (1/2:ℝ) (1+amp m*z))
      · simp [uniformPdf,hy]
    have nn (i:Fin j):0≤uniformPdf (safeWidth m z) (y i):=indicator_nonneg (fun _ _=>(inv_pos.mpr (safe_pos ..)).le) _
    exact mul_le_mul p (by simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>nn i) (fun i _=>u i))
      (Finset.prod_nonneg (fun i _=>nn i)) (by positivity [weight_pos])
  · simp [rawPdf,normalizedDensity,latentWeight,hz]
theorem raw_support (m j:ℕ) (z:ℝ) (y:Fin j→ℝ) (h:0<rawPdf m j (z,y)) : z∈trunc := by
  by_contra H;simp [rawPdf,normalizedDensity,latentWeight,H] at h

theorem hidden_shape {m j:ℕ} (hm:0<m) (hj:j≤m) :
    LogDensity (fun y:Fin j→ℝ=>∫z,rawPdf m j (z,y)) :=
  dropCoordinate (raw_nn m j) (raw_shape hm hj) (raw_slice_integrable m j) (raw_support m j)

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def DensityLaw {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasureSpace E] (μ:Measure E) : Prop :=
  ∃f:E→ℝ,Measurable f ∧ (∀x,0≤f x) ∧ μ=densityMeasure f ∧ LogDensity f

theorem good_prod {A B:Type*} [AddCommMonoid A] [Module ℝ A] [MeasureSpace A] [SFinite (volume:Measure A)]
    [AddCommMonoid B] [Module ℝ B] [MeasureSpace B] [SFinite (volume:Measure B)] {μ:Measure A} {ν:Measure B}
    (a:DensityLaw μ) (b:DensityLaw ν) : DensityLaw (μ.prod ν) := by
  obtain ⟨f,mf,nf,rfl,lf⟩:=a;obtain ⟨g,mg,ng,rfl,lg⟩:=b
  exact ⟨_,(mf.comp measurable_fst).mul (mg.comp measurable_snd),fun p=>mul_nonneg (nf p.1) (ng p.2),
    dens_prod mf mg nf,logDensity_prod nf ng lf lg⟩

theorem good_pi {I:Type*} [Fintype I] {A:I→Type*} [∀i,AddCommMonoid (A i)] [∀i,Module ℝ (A i)] [∀i,MeasureSpace (A i)]
    [∀i,SigmaFinite (volume:Measure (A i))] (μ:∀i,Measure (A i)) [∀i,IsProbabilityMeasure (μ i)] (qs:∀i,DensityLaw (μ i)) :
    DensityLaw (Measure.pi μ) := by
  choose f mf nf eq lf using qs
  letI (i:I) : IsProbabilityMeasure (densityMeasure (f i)) := eq i ▸ (inferInstance : IsProbabilityMeasure (μ i))
  refine ⟨fun p=>∏i,f i (p i),Finset.measurable_prod _ (fun i _=>(mf i).comp (measurable_pi_apply i)),fun _=>Finset.prod_nonneg (fun i _=>nf i _),?_,logDensity_pi f nf lf⟩
  rw [show μ=(fun i=>densityMeasure (f i)) from funext eq];exact dens_pi f mf nf (fun i=>dens_integrable (mf i) (nf i))

theorem noise_good (m i:ℕ) : DensityLaw (noiseLaw m i) := by
  refine ⟨noisePdf m i,noise_meas ..,noise_nn m i,noise_density ..,?_⟩
  have eq : {w|0<noisePdf m i w}=noiseSet m i := Set.ext (noise_pos_iff m i)
  have cv : Convex ℝ (noiseSet m i) := by unfold noiseSet;split <;> first | exact convex_Ioi _ | exact convex_Icc _ _
  unfold LogDensity;rw [eq]
  refine ⟨cv,?_⟩;intro x hx y hy a b ha hb hab
  have G (z:ℝ) (hz:z∈noiseSet m i) : information (noisePdf m i) z=noiseEnergy m i z := by simp [information,noise_on hz]
  rw [G _ (cv hx hy ha hb hab),G _ hx,G _ hy];by_cases h:active m i <;> simp [noiseEnergy,h]

private theorem slice_lint {A : Type*} [MeasureSpace A] {p : A→ℝ} (mp : Measurable p) {g:A→ℝ≥0∞} (mg:Measurable g) :
    (∫⁻x,g x ∂densityMeasure p)=∫⁻x,ENNReal.ofReal (p x)*g x :=
  lintegral_withDensity_eq_lintegral_mul _ mp.ennreal_ofReal mg

theorem drop_density {A : Type*} [MeasureSpace A] [SigmaFinite (volume:Measure A)] {p:ℝ×A→ℝ}
    (mp:Measurable p) (nn:∀x,0≤p x) (int:∀y,Integrable (fun z=>p (z,y))) :
    (densityMeasure p).map Prod.snd = densityMeasure (fun y=>∫z,p (z,y)) := by
  apply Measure.ext_of_lintegral;intro φ mφ
  have mg : Measurable (fun y=>∫z,p (z,y)) := mp.stronglyMeasurable.integral_prod_left'.measurable
  rw [lintegral_map mφ measurable_snd, slice_lint mp (g:=fun x=>φ x.2) (mφ.comp measurable_snd)]
  change (∫⁻ x,ENNReal.ofReal (p x)*φ x.2 ∂(volume:Measure ℝ).prod volume) = _
  have mx : Measurable (fun x:ℝ×A=>ENNReal.ofReal (p x)*φ x.2) := mp.ennreal_ofReal.mul (mφ.comp measurable_snd)
  rw [lintegral_prod_symm _ mx.aemeasurable,
    slice_lint mg mφ]
  apply lintegral_congr;intro y
  rw [ofReal_integral_eq_lintegral_ofReal (int y) (ae_of_all _ (fun z=>nn (z,y)))]
  exact lintegral_mul_const (φ y) (f:=fun x:ℝ=>ENNReal.ofReal (p (x,y))) (mp.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

structure Pick (m : ℕ) where
  ny : ℕ
  nw : ℕ
  ys : Fin ny ↪ Fin m
  ws : Fin nw ↪ Fin m

def Pick.visible {m} (s:Pick m) (p:Row m m) : Row s.ny s.nw := ((p.1.1,fun i=>p.1.2 (s.ys i)),fun i=>p.2 (s.ws i))
def Pick.hidden {m} (s:Pick m) (p:Row m m) : (Fin s.ny→ℝ)×(Fin s.nw→ℝ) := ((s.visible p).1.2,(s.visible p).2)

def maskedNoise {m} (s:Pick m) := Measure.pi (fun i:Fin s.nw=>noiseLaw m (s.ws i))
instance {m} (s:Pick m) : IsProbabilityMeasure (maskedNoise s) := by unfold maskedNoise;infer_instance

theorem visible_law {m} (s:Pick m) : (rowLaw m m m).map s.visible=(Ylaw m s.ny).prod (maskedNoise s) := by
  let g:=fun i:Fin s.ny=>(s.ys i:ℕ)
  let h:=fun i:Fin s.nw=>(s.ws i:ℕ)
  have yM : MeasurePreserving (ys m g) (latent.prod uniformSeeds) (Ylaw m s.ny) :=
    ⟨by unfold ys safeWidth;fun_prop,ys_law g (Fin.val_injective.comp s.ys.injective)⟩
  have wM:=distinct_coords (noiseLaw m) h (Fin.val_injective.comp s.ws.injective)
  rw [rowLaw,Measure.map_map (by unfold Pick.visible;fun_prop) (draw_meas ..)]
  exact (yM.prod wM).map_eq

theorem visible_good {m} (hm:0<m) (s:Pick m) : DensityLaw ((rowLaw m m m).map s.visible) := by
  rw [visible_law];apply good_prod _ (good_pi _ (fun i:Fin s.nw=>noise_good m (s.ws i)))
  exact ⟨_,raw_meas ..,raw_nn m _,raw_probability_density m _,raw_shape hm (by simpa using Fintype.card_le_of_injective s.ys s.ys.injective)⟩

theorem hidden_good {m} (hm:0<m) (s:Pick m) : DensityLaw ((rowLaw m m m).map s.hidden) := by
  have M:Measurable s.visible := by unfold Pick.visible;fun_prop
  have path : (rowLaw m m m).map s.hidden=((Ylaw m s.ny).map Prod.snd).prod (maskedNoise s) := by
    conv_rhs => rw [←(MeasurePreserving.id (maskedNoise s)).map_eq,Measure.map_prod_map _ _ measurable_snd measurable_id,
      ←visible_law,Measure.map_map (measurable_snd.prodMap measurable_id) M]
    rfl
  rw [path];apply good_prod _ (good_pi _ (fun i:Fin s.nw=>noise_good m (s.ws i)))
  rw [raw_probability_density,drop_density (raw_meas m s.ny) (raw_nn m s.ny) (raw_slice_integrable m s.ny)]
  exact ⟨_,(raw_meas m s.ny).stronglyMeasurable.integral_prod_left'.measurable,
    fun y=>integral_nonneg fun z=>raw_nn ..,rfl,hidden_shape hm (by simpa using Fintype.card_le_of_injective s.ys s.ys.injective)⟩

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

/-- Every finite selection of scalar coordinates is grouped into the distinct blocks
it visits. The first group retains the latent coordinate and the second group omits
it. Each injection can order the selected uniform and noise coordinates arbitrarily. -/
def FiniteProjectionDensities (μ : ProbabilityMeasure Path) : Prop :=
  ∀ (r s:ℕ) (b:(Fin r⊕Fin s)↪ℕ) (v:∀i:Fin r,Pick (blockSize (b (.inl i))))
      (h:∀i:Fin s,Pick (blockSize (b (.inr i)))),
    DensityLaw ((μ:Measure Path).map (fun p=>
      (fun i=>(v i).visible (p (b (.inl i))),fun i=>(h i).hidden (p (b (.inr i))))))

theorem all_finite_marginals : FiniteProjectionDensities process := by
  intro r s b v h
  let m (i:Fin r⊕Fin s):=blockSize (b i)
  let μ (i:Fin r⊕Fin s) := seeds (m i)
  let V (i:Fin r) := (rowLaw (m (.inl i)) (m (.inl i)) (m (.inl i))).map (v i).visible
  let H (i:Fin s) := (rowLaw (m (.inr i)) (m (.inr i)) (m (.inr i))).map (h i).hidden
  have mv (i:Fin r) : Measurable (v i).visible := by unfold Pick.visible;fun_prop
  have mh (i:Fin s) : Measurable (h i).hidden := by unfold Pick.hidden Pick.visible;fun_prop
  letI (i:Fin r) : IsProbabilityMeasure (V i) := (Measure.isProbabilityMeasure_map_iff (mv i).aemeasurable).mpr inferInstance
  letI (i:Fin s) : IsProbabilityMeasure (H i) := (Measure.isProbabilityMeasure_map_iff (mh i).aemeasurable).mpr inferInstance
  let fstg (i:Fin r) := (v i).visible ∘ draw (m (.inl i)) (m (.inl i)) (m (.inl i))
  let sndg (i:Fin s) := (h i).hidden ∘ draw (m (.inr i)) (m (.inr i)) (m (.inr i))
  have vm (i:Fin r):MeasurePreserving (fstg i) (μ (.inl i)) (V i) :=
    ⟨(mv i).comp (draw_meas ..),(Measure.map_map (mv i) (draw_meas ..)).symm⟩
  have hm (i:Fin s):MeasurePreserving (sndg i) (μ (.inr i)) (H i) :=
    ⟨(mh i).comp (draw_meas ..),(Measure.map_map (mh i) (draw_meas ..)).symm⟩
  have d:=distinct_coords (fun k=>seeds (blockSize k)) b b.injective
  have split:= (measurePreserving_sumPiEquivProdPi μ).comp d
  have P := ((fintype_law _ V fstg vm).prod (fintype_law _ H sndg hm)).comp split
  have mfull : Measurable (fun p : Path=>
      (fun i=>(v i).visible (p (b (.inl i))),fun i=>(h i).hidden (p (b (.inr i))))) :=
    (measurable_pi_iff.mpr fun i=>(mv i).comp (measurable_pi_apply _)).prodMk
      (measurable_pi_iff.mpr fun i=>(mh i).comp (measurable_pi_apply _))
  change DensityLaw ((underlying.map makePath).map _)
  rw [Measure.map_map mfull makePath_meas]
  have eq : underlying.map ((fun p : Path=>
    (fun i=>(v i).visible (p (b (.inl i))),fun i=>(h i).hidden (p (b (.inr i))))) ∘makePath) =
    (Measure.pi V).prod (Measure.pi H) := P.map_eq
  rw [eq];exact good_prod (good_pi V fun i=>visible_good (size_pos _) (v i)) (good_pi H fun i=>hidden_good (size_pos _) (h i))

end ProcessInformation
end

section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

/-- Li's conjectured process CLT fails. Blocks are ordered by their latent
coordinate followed by alternating uniform and noise coordinates. The quantified
prefixes cover every positive length. Every finite coordinate selection has a
log-concave Lebesgue density and the variance ratio tends to one quarter.
At block endpoints the standardized law converges to the specified nonnormal
convolution of a nondegenerate Gaussian and a bounded nonconstant law. -/
theorem process_counterexample :
    (∀n:ℕ,0<n→∃k j l,j≤blockSize k ∧ l≤j ∧ j≤l+1 ∧ coords k j l=n) ∧
    ∃ (P:ProbabilityMeasure Path) (ρ:∀k j l,Prefix k j l→ℝ)
      (B L:ProbabilityMeasure ℝ) (v:ℝ≥0),
      FiniteProjectionDensities P ∧
      (∀k j l (hj:j≤blockSize k) (hl:l≤j),j≤l+1 →
        (P.map (projection hj (hl.trans hj)):Measure (Prefix k j l))=densityMeasure (ρ k j l) ∧
        Measurable (ρ k j l) ∧ (∀p,0≤ρ k j l p) ∧ LogDensity (ρ k j l) ∧
        MemLp (information (ρ k j l)) 2 (densityMeasure (ρ k j l))) ∧
      (∀ε:ℝ,0<ε→∃N:ℕ,∀k j l,j≤blockSize k→l≤j→j≤l+1→N≤coords k j l→
        |variance (information (ρ k j l)) (densityMeasure (ρ k j l))/(coords k j l:ℝ)-1/4|<ε) ∧
      0<v ∧ (∃C:ℝ,∀ᵐ x ∂(B:Measure ℝ),|x|≤C) ∧
      0<variance id (B:Measure ℝ) ∧
      (L:Measure ℝ)=(B:Measure ℝ) ∗ gaussianReal 0 v ∧
      variance id (L:Measure ℝ)=1 ∧ (∀a:ℝ,∀w:ℝ≥0,(L:Measure ℝ)≠gaussianReal a w) ∧
      Tendsto (fun k=>
        (P.map (projection (k:=k) (j:=blockSize k) (l:=blockSize k) le_rfl le_rfl)).map
          (standardized (ρ k (blockSize k) (blockSize k)))) atTop (𝓝 L) := by
  refine ⟨fun _=>all_lengths,process,prefixPdf,⟨boundedLaw,inferInstance⟩,limitLaw,gaussianVariance,
    all_finite_marginals,?_,?_,gaussianVariance_pos,boundedLaw_compact,?_,rfl,limit_moments.2,limit_not_gaussian,?_⟩
  · intro k j l hj hl _
    have prob:=(projection_law hj (hl.trans hj)).map_eq.trans (prefix_density ..)
    refine ⟨prob,prefix_meas ..,prefix_nn _ _ _,prefix_shape hj,?_⟩
    rw [←prefix_density]
    apply (memLp_congr_ae (prefix_info (k:=k) (j:=j) (l:=l))).mpr
    exact (prefix_lp hj).add (memLp_const ((k+1)*log (massOf latentWeight)))
  · intro ε he;obtain ⟨n,hn⟩:=variance_quarter ε he
    refine ⟨n,fun k j l hj hl close len=>?_⟩
    rw [←prefix_density];exact hn k j l hj hl close len
  · change 0<variance id boundedLaw;rw [boundedLaw_variance];positivity [latentVariance_pos]
  · apply process_endpoint_clt.congr'
    filter_upwards with k;apply Subtype.ext
    change (prefixLaw k (blockSize k) (blockSize k)).map _=((process:Measure Path).map _).map _
    rw [(projection_law (k:=k) (j:=blockSize k) (l:=blockSize k) le_rfl le_rfl).map_eq]

end ProcessInformation
end
