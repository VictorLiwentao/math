module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

namespace RobustPopulation

open MeasureTheory Set Filter
open scoped unitInterval Interval NNReal Topology

abbrev Cube (d : ℕ) := Fin d → I
abbrev Predictor (U : Type*) := ℝ × U → I
abbrev Bound (U : Type*) := Bool → ℝ → U → ℝ

/-- The radius geometry used by the proof. The input slab has first coordinate in [-1,1]. -/
structure Ball (U : Type*) (e : ℝ) where
  perturb : ℝ × U → ℝ × U → Prop
  displacement : ∀ {x y}, perturb x y → |x.1-y.1| ≤ e
  horizontal : ∀ {s z : ℝ} {u : U}, z ∈ Icc (-1) 1 → |s-z| ≤ e → perturb (s,u) (z,u)

def density (t : ℝ) := (1+t)/3
def optimum (e : ℝ) := (2*e+e^2)/3
def weighted {U : Type*} (b : Bound U) (u : U) (t : ℝ) := density t*(b false t u+b true t u)
def mean {U : Type*} [MeasurableSpace U] (μ : Measure U) (b : Bound U) :=
  ∫ u, ∫ t in (0:ℝ)..1, weighted b u t ∂volume ∂μ

/-- An integrable upper bound on the two conditional worst-case absolute losses.
Taking the infimum is upper expectation and also covers nonmeasurable predictors. -/
def Envelope {U : Type*} [MeasurableSpace U] (μ : Measure U) {e : ℝ} (A : Ball U e)
    (f : Predictor U) (b : Bound U) : Prop :=
  (∀ u t, t ∈ Icc (0:ℝ) 1 → ∀ z v, z ∈ Icc (-1:ℝ) 1 →
    (A.perturb (-t,u) (z,v) → (f (z,v) : ℝ) ≤ b false t u) ∧
    (A.perturb (t,u) (z,v) → 1-(f (z,v):ℝ) ≤ b true t u)) ∧
  (∀ u, IntervalIntegrable (weighted b u) volume 0 1) ∧
  Integrable (fun u => ∫ t in (0:ℝ)..1, weighted b u t) μ

def costs {U : Type*} [MeasurableSpace U] (μ : Measure U) {e : ℝ} (A : Ball U e) (f : Predictor U) :=
  {r : ℝ | ∃ b, Envelope μ A f b ∧ mean μ b = r}
def risk {U : Type*} [MeasurableSpace U] (μ : Measure U) {e : ℝ} (A : Ball U e) (f : Predictor U) :=
  sInf (costs μ A f)

theorem mass_band (a : ℝ) :
    (∫ t in (0:ℝ)..a, 2*density t) = optimum a := by
  simp only [density]
  calc
    _ = ∫ t in (0:ℝ)..a, ((2/3:ℝ)+(2/3)*t) := by apply intervalIntegral.integral_congr;intro t _;ring
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => (2/3:ℝ)) (g := fun t : ℝ => (2/3:ℝ)*t) intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable ..),intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,integral_id]
      simp [optimum];ring

theorem normalized : (∫ t in (0:ℝ)..1, 2*density t) = 1 := by rw [mass_band];norm_num [optimum]

def bracket {U : Type*} (f : Predictor U) (u : U) (z : ℝ) := (f (-z,u):ℝ)+1-(f (z,u):ℝ)
def penalty {U : Type*} (f : Predictor U) (u : U) (z : ℝ) := 2*z/3*bracket f u z

theorem bracket_nonneg {U : Type*} (f : Predictor U) (u : U) (z : ℝ) : 0 ≤ bracket f u z := by
  unfold bracket
  linarith [(f (-z,u)).property.1,(f (z,u)).property.2]

theorem paired {U : Type*} [MeasurableSpace U] {μ : Measure U} {e : ℝ} {A : Ball U e}
    {f : Predictor U} {b : Bound U} (hb : Envelope μ A f b) (e₀ : 0 < e) (e₁ : e < 1/2)
    (u : U) (z : ℝ) (hz : z ∈ Icc 0 e) :
    2*density (e-z)+penalty f u z ≤ weighted b u (e-z)+weighted b u (e+z) := by
  have h₀ := hz.1
  have h₁ := hz.2
  have lo : e-z ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hi : e+z ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have zp : z ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have zm : -z ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have p := (hb.1 u _ lo z u zp).1 (A.horizontal zp (abs_le.mpr ⟨by linarith,by linarith⟩))
  have q := (hb.1 u _ lo (-z) u zm).2 (A.horizontal zm (abs_le.mpr ⟨by linarith,by linarith⟩))
  have r := (hb.1 u _ hi (-z) u zm).1 (A.horizontal zm (abs_le.mpr ⟨by linarith,by linarith⟩))
  have s := (hb.1 u _ hi z u zp).2 (A.horizontal zp (abs_le.mpr ⟨by linarith,by linarith⟩))
  have dlo : 0 ≤ density (e-z) := by dsimp [density];linarith
  have dhi : 0 ≤ density (e+z) := by dsimp [density];linarith
  have sum := add_le_add (mul_le_mul_of_nonneg_left (add_le_add p q) dlo)
    (mul_le_mul_of_nonneg_left (add_le_add r s) dhi)
  dsimp [weighted,penalty,bracket,density] at *
  linarith only [sum]

theorem weighted_nonneg {U : Type*} [MeasurableSpace U] {μ : Measure U} {e : ℝ} {A : Ball U e}
    {f : Predictor U} {b : Bound U} (hb : Envelope μ A f b) (he : 0 ≤ e)
    (u : U) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ weighted b u t := by
  have tp : t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have tn : -t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have p := (hb.1 u t ht (-t) u tn).1 (A.horizontal tn (by simpa using he))
  have q := (hb.1 u t ht t u tp).2 (A.horizontal tp (by simpa using he))
  have m := (f (-t,u)).property.1
  have n := (f (t,u)).property.2
  exact mul_nonneg (by dsimp [density];linarith [ht.1]) (by linarith)

theorem fold_integral {e : ℝ} (he : 0 < e) (hu : e < 1/2) {F : ℝ → ℝ}
    (hf : IntervalIntegrable F volume 0 1) (nn : ∀ t ∈ Icc 0 1, 0 ≤ F t) :
    IntervalIntegrable (fun z => F (e-z)+F (e+z)) volume 0 e ∧
       (∫ z in (0:ℝ)..e, F (e-z)+F (e+z)) ≤ ∫ t in (0:ℝ)..1, F t := by
  have sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable F volume a b := by
    apply hf.mono_set
    rw [uIcc_of_le hab,uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc ha hb
  have l := sub (a:=0) (b:=e) (by norm_num) he.le (by linarith)
  have r := sub (a:=e) (b:=e+e) he.le (by linarith) (by linarith)
  have left : IntervalIntegrable (fun z => F (e-z)) volume 0 e := by
    simpa using l.symm.comp_sub_left e
  have right : IntervalIntegrable (fun z => F (e+z)) volume 0 e := by
    simpa using r.comp_add_left e
  refine ⟨left.add right,?_⟩
  rw [intervalIntegral.integral_add left right,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_left,sub_zero,sub_self,add_zero,intervalIntegral.integral_add_adjacent_intervals l r]
  exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht => nn t ⟨ht.1.le,ht.2⟩))) hf

theorem slice_lower {U : Type*} [MeasurableSpace U] {μ : Measure U} {e : ℝ} {A : Ball U e}
    {f : Predictor U} {b : Bound U} (hb : Envelope μ A f b) (he : 0 < e) (hu : e < 1/2)
    (u : U) {G : ℝ → ℝ} (Gint : IntervalIntegrable G volume 0 e)
    (leG : ∀ z ∈ Icc 0 e, G z ≤ penalty f u z) :
    optimum e + (∫ z in (0:ℝ)..e, G z) ≤ ∫ t in (0:ℝ)..1, weighted b u t := by
  obtain ⟨integrable,folded⟩ := fold_integral he hu (hb.2.1 u) (fun _ => weighted_nonneg hb he.le u)
  have dint : IntervalIntegrable (fun z => 2*density (e-z)) volume 0 e := (show Continuous (fun z => 2*density (e-z)) by unfold density;fun_prop).intervalIntegrable ..
  have deq : (∫ z in (0:ℝ)..e, 2*density (e-z)) = optimum e := by
    change (∫ z in (0:ℝ)..e, (fun t => 2*density t) (e-z)) = _
    simpa only [sub_zero,sub_self,mass_band] using
      (intervalIntegral.integral_comp_sub_left (a:=0) (b:=e) (fun t => 2*density t) e)
  rw [← deq,← intervalIntegral.integral_add dint Gint]
  exact (intervalIntegral.integral_mono_on he.le (dint.add Gint) integrable
    (fun z hz => (add_le_add le_rfl (leG z hz)).trans (paired hb he hu u z hz))).trans folded

def cutoff {U : Type*} (k : ℝ) : Bound U := fun _ t _ => if t ≤ k then 1 else 0

theorem weighted_cutoff {U : Type*} (k : ℝ) (u : U) :
    weighted (cutoff k) u = (Iic k).indicator (fun t => 2*density t) := by
  funext t
  by_cases h : t ≤ k <;> simp [weighted,cutoff,Set.indicator,h,mul_comm] <;> norm_num

theorem cutoff_inner {U : Type*} (u : U) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, weighted (cutoff k) u t) = optimum k := by
  rw [weighted_cutoff]
  exact (intervalIntegral.integral_indicator (f:=fun t => 2*density t) (μ:=volume) hk).trans (mass_band k)

theorem cutoff_envelope {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e k : ℝ} (A : Ball U e) (f : Predictor U) (hk : k ∈ Icc (0:ℝ) 1)
    (correct : ∀ u t, t ∈ Icc (0:ℝ) 1 → k < t → ∀ z v, z ∈ Icc (-1:ℝ) 1 →
      (A.perturb (-t,u) (z,v) → (f (z,v):ℝ)=0) ∧
      (A.perturb (t,u) (z,v) → (f (z,v):ℝ)=1)) :
    Envelope μ A f (cutoff k) ∧ mean μ (cutoff k : Bound U) = optimum k := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro u t ht z v hz
    by_cases h : t ≤ k
    · simp only [cutoff,h,if_true]
      exact ⟨fun _ => (f _).property.2,fun _ => by linarith [(f (z,v)).property.1]⟩
    · simp only [cutoff,h,if_false]
      obtain ⟨a,b⟩ := correct u t ht (lt_of_not_ge h) z v hz
      exact ⟨fun ok => (a ok).le,fun ok => by rw [b ok];norm_num⟩
  · intro u
    rw [weighted_cutoff,intervalIntegrable_iff]
    apply IntegrableOn.indicator _ measurableSet_Iic
    exact ((show Continuous (fun t => 2*density t) by unfold density;fun_prop).intervalIntegrable 0 1).def' 
  · simpa only [cutoff_inner _ hk] using (integrable_const (optimum k) (μ := μ))
  · simp [mean,cutoff_inner _ hk]

theorem nonempty_costs {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (A : Ball U e) (f : Predictor U) : (costs μ A f).Nonempty := by
  obtain ⟨env,eq⟩ := cutoff_envelope μ A f (k:=1) ⟨by norm_num,le_rfl⟩
    (fun _ _ ht late => (not_lt_of_ge ht.2 late).elim)
  exact ⟨_,cutoff 1,env,eq⟩

theorem mean_lower {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {e : ℝ}
    {A : Ball U e} {f : Predictor U} {b : Bound U} (hb : Envelope μ A f b) {C : ℝ}
    (pointwise : ∀ u, C ≤ ∫ t in (0:ℝ)..1, weighted b u t) : C ≤ mean μ b := by
  simpa [mean] using integral_mono (μ:=μ) (integrable_const C) hb.2.2 pointwise

theorem optimum_lower {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball U e) (f : Predictor U) : optimum e ≤ risk μ A f := by
  apply le_csInf (nonempty_costs μ A f)
  rintro c ⟨b,hb,rfl⟩
  apply mean_lower hb
  intro u
  have := slice_lower hb he hu u (G := fun _ => 0) (by simp)
    (fun z hz => mul_nonneg (by linarith [hz.1]) (bracket_nonneg f u z))
  simpa using this

theorem bounded_costs {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball U e) (f : Predictor U) : BddBelow (costs μ A f) := by
  refine ⟨0,?_⟩
  rintro c ⟨b,hb,rfl⟩
  exact mean_lower hb (fun u => intervalIntegral.integral_nonneg (by norm_num)
    (fun _ => weighted_nonneg hb he.le u))

theorem bracket_cont {U : Type*} [TopologicalSpace U] {f : Predictor U} (hf : Continuous f) :
    Continuous (fun y : U × ℝ => bracket f y.1 y.2) :=
  ((continuous_subtype_val.comp (hf.comp (continuous_snd.neg.prodMk continuous_fst))).add continuous_const).sub
    (continuous_subtype_val.comp (hf.comp (continuous_snd.prodMk continuous_fst)))

theorem penalty_cont {U : Type*} [TopologicalSpace U] {f : Predictor U} (hf : Continuous f) :
    Continuous (fun y : U × ℝ => penalty f y.1 y.2) :=
  ((continuous_const.mul continuous_snd).div_const _).mul (bracket_cont hf)

theorem gap_pos {U : Type*} [TopologicalSpace U] {f : Predictor U} (hf : Continuous f)
    {e : ℝ} (he : 0 < e) (u : U) : 0 < ∫ z in (0:ℝ)..e, penalty f u z := by
  have c : Continuous (bracket f u) := (bracket_cont hf).comp (continuous_const.prodMk continuous_id)
  have p : Continuous (penalty f u) := (penalty_cont hf).comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.integral_pos he p.continuousOn
  · intro z hz
    exact mul_nonneg (by linarith [hz.1]) (bracket_nonneg f u z)
  have one : bracket f u 0 = 1 := by simp [bracket]
  obtain ⟨d,hd,close⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=0)) (1/2) (by norm_num)
  let z := min d e / 2
  have h₀ : 0 < z := div_pos (lt_min hd he) (by norm_num)
  have h₁ : z ≤ e := by dsimp [z];linarith [min_le_right d e]
  have h₂ : z < d := by dsimp [z];linarith [min_le_left d e]
  have h := close (x:=z) (by simpa [Real.dist_eq,abs_of_pos h₀] using h₂)
  rw [Real.dist_eq,one,abs_lt] at h
  exact ⟨z,⟨h₀.le,h₁⟩,mul_pos (by positivity) (by linarith [h.1])⟩

theorem continuous_misses {U : Type*} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball U e) {f : Predictor U} (hf : Continuous f) :
    optimum e < risk μ A f := by
  let g := fun u => ∫ z in (0:ℝ)..e, penalty f u z
  have cont : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact penalty_cont hf
  obtain ⟨u,_,minim⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.continuousOn
  have gp : 0 < g u := gap_pos hf he u
  apply lt_of_lt_of_le (show optimum e < optimum e + g u by linarith)
  apply le_csInf (nonempty_costs μ A f)
  rintro c ⟨b,hb,rfl⟩
  apply mean_lower hb
  intro v
  have pc : Continuous (penalty f v) := (penalty_cont hf).comp (continuous_const.prodMk continuous_id)
  exact (add_le_add le_rfl (minim (Set.mem_univ v))).trans
    (slice_lower hb he hu v (pc.intervalIntegrable ..) (fun _ _ => le_rfl))

def threshold {U : Type*} : Predictor U := fun x => if 0 < x.1 then 1 else 0

theorem threshold_optimal {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball U e) : risk μ A threshold = optimum e := by
  apply le_antisymm _ (optimum_lower μ he hu A threshold)
  apply csInf_le (bounded_costs μ he hu A threshold)
  refine ⟨cutoff e,cutoff_envelope μ A threshold ⟨he.le,by linarith⟩ ?_⟩
  intro u t ht h z v hz
  constructor
  · intro adm
    have d := (abs_le.mp (A.displacement adm)).1
    change -e ≤ -t-z at d
    simp [threshold,show ¬0<z by linarith]
  · intro adm
    have d := (abs_le.mp (A.displacement adm)).2
    change t-z ≤ e at d
    simp [threshold,show 0<z by linarith]

def rampVal (h s : ℝ) := (max (s+h) 0 - max (s-h) 0)/(2*h)

theorem ramp_range {h : ℝ} (hp : 0<h) (s : ℝ) : rampVal h s ∈ Icc (0:ℝ) 1 := by
  unfold rampVal
  constructor
  · apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (max_le_max (by linarith : s-h ≤ s+h) le_rfl)
  · rw [div_le_iff₀ (by positivity)]
    rcases le_total (s+h) 0 with a|a <;> rcases le_total (s-h) 0 with b|b <;>
      simp [max_eq_left,max_eq_right,a,b] <;> linarith

def ramp {U : Type*} (h : ℝ) (hp : 0<h) : Predictor U := fun x => ⟨rampVal h x.1,ramp_range hp x.1⟩

theorem ramp_cont {U : Type*} [TopologicalSpace U] (h : ℝ) (hp : 0<h) : Continuous (ramp h hp : Predictor U) := by
  apply Continuous.subtype_mk
  unfold rampVal;fun_prop

theorem ramp_upper {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e h : ℝ} (he : 0 < e) (hu : e < 1/2) (hp : 0<h) (small : h < 1/2-e) (A : Ball U e) :
    risk μ A (ramp h hp) ≤ optimum (e+h) := by
  apply csInf_le (bounded_costs μ he hu A _)
  refine ⟨cutoff (e+h),cutoff_envelope μ A (ramp h hp) ⟨by linarith,by linarith⟩ ?_⟩
  intro u t ht late z v hz
  constructor
  · intro adm
    have d := (abs_le.mp (A.displacement adm)).1
    change -e ≤ -t-z at d
    simp [ramp,rampVal,max_eq_right (by linarith : z+h ≤ 0),max_eq_right (by linarith : z-h ≤ 0)]
  · intro adm
    have d := (abs_le.mp (A.displacement adm)).2
    change t-z ≤ e at d
    simp only [ramp,rampVal,max_eq_left (by linarith : 0 ≤ z+h),max_eq_left (by linarith : 0 ≤ z-h)]
    field_simp
    ring

/-- Direct supremum of the absolute loss for a fixed sample, parametrized by its
sign and its nonnegative magnitude. -/
def losses {U : Type*} {e : ℝ} (A : Ball U e) (f : Predictor U) (sign : Bool) (t : ℝ) (u : U) :=
  {r : ℝ | ∃ z v, z ∈ Icc (-1:ℝ) 1 ∧ A.perturb ((if sign then t else -t),u) (z,v) ∧
    (if sign then 1-(f (z,v):ℝ) else (f (z,v):ℝ))=r}
def worst {U : Type*} {e : ℝ} (A : Ball U e) (f : Predictor U) : Bound U :=
  fun sign t u => sSup (losses A f sign t u)

theorem loss_bounded {U : Type*} {e : ℝ} (A : Ball U e) (f : Predictor U) (sign : Bool) (t : ℝ) (u : U) :
    BddAbove (losses A f sign t u) := by
  refine ⟨1,?_⟩
  rintro _ ⟨z,v,_,_,rfl⟩
  cases sign
  · exact (f _).property.2
  · simp only [Bool.true_eq,if_true]
    linarith [(f (z,v)).property.1]

theorem risk_eq_expectation {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball U e) (f : Predictor U)
    (slices : ∀ u, IntervalIntegrable (weighted (worst A f) u) volume 0 1)
    (outer : Integrable (fun u => ∫ t in (0:ℝ)..1, weighted (worst A f) u t) μ) :
    risk μ A f = mean μ (worst A f) := by
  apply le_antisymm
  · apply csInf_le (bounded_costs μ he hu A f)
    refine ⟨worst A f,⟨?_,slices,outer⟩,rfl⟩
    intro u t ht z v hz
    exact ⟨fun a => le_csSup (loss_bounded A f false t u) ⟨z,v,hz,a,rfl⟩,
      fun a => le_csSup (loss_bounded A f true t u) ⟨z,v,hz,a,rfl⟩⟩
  · apply le_csInf (nonempty_costs μ A f)
    rintro r ⟨b,hb,rfl⟩
    apply integral_mono outer hb.2.2
    intro u
    apply intervalIntegral.integral_mono_on (by norm_num) (slices u) (hb.2.1 u)
    intro t ht
    have comparison (s : Bool) : worst A f s t u ≤ b s t u := by
      have c : (if s then t else -t) ∈ Icc (-1:ℝ) 1 := by
        cases s <;> simp <;> constructor <;> linarith [ht.1,ht.2]
      apply csSup_le
      · exact ⟨_,_,u,c,A.horizontal c (by simpa using he.le),rfl⟩
      · rintro _ ⟨z,v,hz,adm,rfl⟩
        cases s
        · exact (hb.1 u t ht z v hz).1 adm
        · exact (hb.1 u t ht z v hz).2 adm
    exact mul_le_mul_of_nonneg_left (add_le_add (comparison _) (comparison _)) (by dsimp [density];linarith [ht.1])

def clip (x : ℝ) := min 1 (max (-1) x)
def slab (U : Type*) := (Icc (-1:ℝ) 1) ×ˢ (Set.univ : Set U)

theorem continuous_on_misses {U : Type*} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball U e) {f : Predictor U} (hf : ContinuousOn f (slab U)) :
    optimum e < risk μ A f := by
  let F : Predictor U := fun x => f (clip x.1,x.2)
  have fc : Continuous F := hf.comp_continuous (by dsimp [clip];fun_prop) (fun x => by
    refine ⟨⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩,trivial⟩)
  have eq (z : ℝ) (v : U) (hz : z ∈ Icc (-1:ℝ) 1) : F (z,v) = f (z,v) := by
    simp [F,clip,max_eq_right hz.1,min_eq_right hz.2]
  have same : costs μ A F = costs μ A f := by
    ext r
    constructor <;> rintro ⟨b,⟨hb,int,integr⟩,meanEq⟩ <;> refine ⟨b,⟨?_,int,integr⟩,meanEq⟩ <;>
      intro u t ht z v hz <;> simpa [eq z v hz] using hb u t ht z v hz
  simpa only [risk,same] using continuous_misses μ he hu A fc

def lpBall (d : ℕ) {e p : ℝ} (he : 0 ≤ e) (hp : 0 < p) : Ball (Cube d) e where
  perturb x y := |x.1-y.1|^p + ∑ i, |(x.2 i : ℝ)-(y.2 i : ℝ)|^p ≤ e^p
  displacement := by
    intro x y h
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) he hp).mp
    exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _))).trans h
  horizontal := by
    intro s z u _ dist
    simpa [Real.zero_rpow hp.ne'] using (Real.rpow_le_rpow (abs_nonneg _) dist hp.le)

def supBall (d : ℕ) (e : ℝ) (he : 0 ≤ e) : Ball (Cube d) e where
  perturb x y := |x.1-y.1| ≤ e ∧ ∀ i, |(x.2 i : ℝ)-(y.2 i : ℝ)| ≤ e
  displacement := fun h => h.1
  horizontal := fun _ h => ⟨h,fun _ => by simpa using he⟩

theorem nonattainment (d : ℕ) {e : ℝ} (he : 0 < e) (hu : e < 1/2) (A : Ball (Cube d) e) :
    risk volume A threshold = optimum e ∧
    (∀ f : Predictor (Cube d), optimum e ≤ risk volume A f) ∧
    (∀ f : Predictor (Cube d), ContinuousOn f (slab (Cube d)) → optimum e < risk volume A f) ∧
    ∀ η : ℝ, 0 < η → ∃ h : ℝ, ∃ hp : 0 < h, h < 1/2-e ∧
      risk volume A (ramp h hp) < optimum e+η := by
  refine ⟨threshold_optimal _ he hu A,optimum_lower _ he hu A,fun _ => continuous_on_misses _ he hu A,?_⟩
  intro η pos
  let h := min (1/2-e) (min 1 η)/2
  have hp : 0 < h := by dsimp [h];exact div_pos (lt_min (by linarith) (lt_min (by norm_num) pos)) (by norm_num)
  have small : h < 1/2-e := by dsimp [h];linarith [min_le_left (1/2-e) (min 1 η)]
  have hη : h < η := by dsimp [h];linarith [(min_le_right (1/2-e) (min 1 η)).trans (min_le_right 1 η)]
  refine ⟨h,hp,small,(ramp_upper _ he hu hp small A).trans_lt ?_⟩
  unfold optimum
  nlinarith [mul_pos hp (show 0 < 1-2*e-h by linarith)]

end RobustPopulation
