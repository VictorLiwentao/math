module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Metric
open scoped Nat ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
def dim (n : ℕ) : ℝ := n+1
def normalizer (n : ℕ) := dim n * volume.real (ball (0 : Space n) 1) * n.factorial

theorem normalizer_pos (n : ℕ) : 0<normalizer n := by
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos ((measure_ball_pos volume _ zero_lt_one).ne') (measure_ball_lt_top.ne)
  exact mul_pos (mul_pos (by dsimp [dim]; positivity) hv) (by positivity)

theorem radial_moment (n k : ℕ) :
    Integrable (fun x : Space n => Real.exp (-‖x‖)*‖x‖^k) ∧
    (∫ x : Space n, Real.exp (-‖x‖)*‖x‖^k) =
      dim n * volume.real (ball (0 : Space n) 1) * ((n+k).factorial:ℝ) := by
  let g := fun r : ℝ => Real.exp (-r)*r^k
  have heq : (fun r : ℝ => r^(Module.finrank ℝ (Space n)-1) • g r) =
      fun r : ℝ => Real.exp (-r)*r^((n+k+1:ℕ)-1:ℝ) := by
    funext r
    rw [show ((n+k+1:ℕ):ℝ)-1=((n+k:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
    simp [g,pow_add,mul_assoc,mul_comm,mul_left_comm]
  have pos : 0<((n+k+1:ℕ):ℝ) := by positivity
  refine ⟨(integrable_fun_norm_addHaar volume (f:=g)).mpr (by rw [heq]; exact Real.GammaIntegral_convergent pos),?_⟩
  change (∫ x : Space n, g ‖x‖)=_
  rw [integral_fun_norm_addHaar (E:=Space n) volume g,heq,←Real.Gamma_eq_integral pos]
  rw [Nat.cast_succ,Real.Gamma_nat_eq_factorial]
  simp [dim,nsmul_eq_mul,smul_eq_mul,mul_assoc]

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

def baseDensity (n : ℕ) (x : Space n) := Real.exp (-‖x‖)/normalizer n
def baseLaw (n : ℕ) := densityMeasure (baseDensity n)
theorem baseDensity_pos (n : ℕ) (x : Space n) : 0<baseDensity n x :=
  div_pos (Real.exp_pos _) (normalizer_pos n)
theorem baseDensity_measurable (n : ℕ) : Measurable (baseDensity n) := by unfold baseDensity; fun_prop

theorem base_moment (n k : ℕ) :
    Integrable (fun x : Space n => ‖x‖^k) (baseLaw n) ∧
      (∫ x : Space n,‖x‖^k ∂baseLaw n) = ((n+k).factorial:ℝ)/n.factorial := by
  have := radial_moment n k
  have factor : (fun x : Space n => baseDensity n x * ‖x‖^k) =
      fun x => (Real.exp (-‖x‖)*‖x‖^k)/normalizer n := by ext;unfold baseDensity; ring
  rw [baseLaw,density_integrable (baseDensity_measurable n) (fun x => (baseDensity_pos n x).le),
    density_integral (baseDensity_measurable n) (fun x => (baseDensity_pos n x).le),factor,
    integral_div,this.2]
  refine ⟨this.1.div_const _,?_⟩
  have hn := normalizer_pos n
  unfold normalizer at hn ⊢
  have h1 : dim n≠0 := fun h => by simp [h] at hn
  have h2 : volume.real (ball (0 : Space n) 1)≠0 := fun h => by simp [h] at hn
  field_simp


instance base_probability (n : ℕ) : IsProbabilityMeasure (baseLaw n) := by
  have h := (base_moment n 0).2
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const,field] using h

def radiusZ (n : ℕ) (x : Space n) := (‖x‖-dim n)/Real.sqrt (dim n)
theorem dim_pos (n : ℕ) : 0<dim n := by dsimp [dim];positivity

theorem central_statistics (n : ℕ) :
    Integrable (radiusZ n) (baseLaw n) ∧
    Integrable (fun x => radiusZ n x ^ 2) (baseLaw n) ∧
    Integrable (fun x => radiusZ n x ^ 4) (baseLaw n) ∧
    (∫ x, radiusZ n x ∂baseLaw n) = 0 ∧
    (∫ x, radiusZ n x ^ 2 ∂baseLaw n) = 1 ∧
    (∫ x, radiusZ n x ^ 4 ∂baseLaw n) = 3+6/dim n := by
  let d := dim n
  let μ := baseLaw n
  have M (k : ℕ) := base_moment n k
  have i1 : Integrable (fun x : Space n => ‖x‖) μ := by simpa [μ] using (M 1).1
  have i2 : Integrable (fun x : Space n => ‖x‖^2) μ := (M 2).1
  have i3 : Integrable (fun x : Space n => ‖x‖^3) μ := (M 3).1
  have i4 : Integrable (fun x : Space n => ‖x‖^4) μ := (M 4).1
  have consti (c : ℝ) : Integrable (fun _ : Space n => c) μ := integrable_const _
  have ms1 : (∫ x : Space n, ‖x‖ ∂μ) = d := by
    simpa [μ,d,dim,Nat.factorial_succ,field] using (M 1).2
  have ms2 : (∫ x : Space n, ‖x‖^2 ∂μ) = (d+1)*d := by
    rw [(M 2).2]; simp [d,dim,Nat.factorial_succ,field] <;> ring
  have ms3 : (∫ x : Space n, ‖x‖^3 ∂μ) = (d+2)*(d+1)*d := by
    rw [(M 3).2]; simp [d,dim,Nat.factorial_succ,field] <;> ring
  have ms4 : (∫ x : Space n, ‖x‖^4 ∂μ) = (d+3)*(d+2)*(d+1)*d := by
    rw [(M 4).2]; simp [d,dim,Nat.factorial_succ,field] <;> ring
  have hr : (Real.sqrt d)^2 = d := Real.sq_sqrt (dim_pos n).le
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (dim_pos n)
  have hd : d≠0 := (dim_pos n).ne'
  have e2 : (fun x : Space n => radiusZ n x ^ 2) = fun x =>
      (‖x‖^2 - (2*d)*‖x‖ + d^2)/d := by
    ext x; change ((‖x‖-d)/Real.sqrt d)^2=_; rw [div_pow,hr];ring
  have e4 : (fun x : Space n => radiusZ n x ^ 4) = fun x =>
      (‖x‖^4 - (4*d)*‖x‖^3 + (6*d^2)*‖x‖^2 - (4*d^3)*‖x‖ + d^4)/d^2 := by
    ext x; change ((‖x‖-d)/Real.sqrt d)^4=_; rw [div_pow,show (Real.sqrt d)^4=d^2 by nlinarith [congrArg (fun x : ℝ => x^2) hr]];ring
  change Integrable _ μ ∧ Integrable _ μ ∧ Integrable _ μ ∧ _ ∧ _ ∧ _
  rw [e2,e4]
  have p1 := i1.sub (consti d)
  have p20 : Integrable (fun x : Space n => ‖x‖^2-(2*d)*‖x‖) μ := i2.sub (i1.const_mul (2*d))
  have p2 := p20.add (consti (d^2))
  have p31 : Integrable (fun x : Space n => ‖x‖^4 - (4*d)*‖x‖^3) μ := i4.sub (i3.const_mul (4*d))
  have p32 : Integrable (fun x : Space n => ‖x‖^4 - (4*d)*‖x‖^3 + (6*d^2)*‖x‖^2) μ := p31.add (i2.const_mul (6*d^2))
  have p33 : Integrable (fun x : Space n => ‖x‖^4 - (4*d)*‖x‖^3 + (6*d^2)*‖x‖^2 - (4*d^3)*‖x‖) μ := p32.sub (i1.const_mul (4*d^3))
  have p4 := p33.add (consti (d^4))
  refine ⟨p1.div_const _,p2.div_const _,p4.div_const _,?_,?_,?_⟩
  · change (∫ x : Space n,(‖x‖-d)/Real.sqrt d ∂μ)=0
    rw [integral_div,integral_sub i1 (consti _),ms1];simp
  · change (∫ x : Space n,(_ + d^2)/d ∂μ)=1
    rw [integral_div,integral_add p20 (consti _),integral_sub i2 (i1.const_mul _),integral_const_mul,ms1,ms2];simp;field_simp;ring
  · change (∫ x : Space n,(_ + d^4)/d^2 ∂μ)=3+6/d
    rw [integral_div,integral_add p33 (consti _),integral_sub p32 (i1.const_mul _),integral_add p31 (i2.const_mul _),integral_sub i4 (i3.const_mul _)]
    simp only [integral_const_mul,ms1,ms2,ms3,ms4,integral_const,smul_eq_mul,probReal_univ,one_mul]
    field_simp;ring

end InformationFluctuations

namespace InformationFluctuations
open MeasureTheory Set Real
open scoped NNReal ENNReal
def clip (C y : ℝ) := min C (max (-C) y)
def weight (a C θ y : ℝ) := if y≤C then Real.exp (a*(y-θ*clip C y)) else 0

theorem abs_clip {C : ℝ} (h : 0≤C) (y : ℝ) : |clip C y|≤C := by
  rw [abs_le];unfold clip; constructor <;> grind
theorem weight_nonneg (a C θ y : ℝ) : 0≤weight a C θ y := by unfold weight;split <;> positivity
theorem weight_one_le {a : ℝ} (a0 : 0≤a) (C y : ℝ) : weight a C 1 y ≤ 1 := by
  unfold weight;split
  · rename_i h
    rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos a0 (by unfold clip;grind)
  · norm_num
theorem weight_one_middle (a : ℝ) {C y : ℝ} (h : |y|≤C) :
    weight a C 1 y=1 ∧ clip C y=y := by
  obtain ⟨l,r⟩ := abs_le.mp h
  simp [weight,clip,max_eq_right l,min_eq_right r,r]

theorem uniform_weight {a C θ : ℝ} (a0 : 0≤a) (C0 : 0≤C) (t : θ∈Icc 0 1) (y : ℝ) :
    weight a C θ y ≤ Real.exp (a*(2*C)) := by
  unfold weight; split
  · rename_i hy
    apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ a0
    have hc := abs_le.mp (abs_clip C0 y)
    have hl : -C≤θ*clip C y := by nlinarith [mul_le_mul_of_nonneg_left hc.1 t.1,mul_le_mul_of_nonneg_right t.2 C0]
    linarith
  · positivity

theorem clip_error {a C : ℝ} (a0 : 0≤a) (hC : 1≤C) (y : ℝ) (k : ℕ) (hk : k≤2) :
    |weight a C 1 y * (clip C y)^k-y^k| ≤ (2/C)*y^4 := by
  have c0 : 0<C := by linarith
  by_cases hy : |y|≤C
  · obtain ⟨h,g⟩ := weight_one_middle a hy
    simp [h,g];positivity
  have h1 : 1≤|y| := hC.trans (le_of_not_ge hy)
  have cs : |clip C y|≤|y| := (abs_clip c0.le _).trans (le_of_not_ge hy)
  have w0 := weight_nonneg a C 1 y
  have w1 := weight_one_le a0 C y
  have hkk : |y|^k ≤ |y|^2 := pow_le_pow_right₀ h1 hk
  have h4 : |y|^2*C ≤ y^4 := by
    have hyC : C≤|y| := le_of_not_ge hy
    have a2 : |y|^2*C ≤ |y|^2*|y| := mul_le_mul_of_nonneg_left hyC (sq_nonneg _)
    calc
      _ ≤ _ := a2
      _ ≤ |y|^4 := by nlinarith [mul_nonneg (show 0≤|y|^3 by positivity) (sub_nonneg.mpr h1)]
      _ = y^4 := by rw [Even.pow_abs (by decide : Even 4)]
  have hw : |weight a C 1 y * (clip C y)^k| ≤ |y|^2 := by
    rw [abs_mul,abs_of_nonneg w0,abs_pow]
    exact (mul_le_mul_of_nonneg_right w1 (by positivity)).trans (by simpa using (pow_le_pow_left₀ (abs_nonneg _) cs k).trans hkk)
  calc
    _ ≤ |weight a C 1 y*(clip C y)^k|+|y^k| := abs_sub _ _
    _ ≤ 2*|y|^2 := by rw [abs_pow];linarith
    _ ≤ _ := by rw [div_mul_eq_mul_div]; apply (le_div_iff₀ c0).mpr; nlinarith [h4]

def tiltedMoment (n : ℕ) (C θ : ℝ) (k : ℕ) :=
  ∫ x,weight (Real.sqrt (dim n)) C θ (radiusZ n x)*(clip C (radiusZ n x))^k ∂baseLaw n

theorem clip_meas (n : ℕ) (C : ℝ) : Measurable (fun x : Space n => clip C (radiusZ n x)) := by
  unfold clip radiusZ;fun_prop

theorem weight_meas (n : ℕ) (a C θ : ℝ) :
    Measurable (fun x : Space n => weight a C θ (radiusZ n x)) := by
  unfold weight
  exact Measurable.ite (measurableSet_le (by unfold radiusZ;fun_prop) measurable_const)
    (by unfold clip radiusZ;fun_prop) measurable_const

theorem uniform_moment_bound {a C θ : ℝ} (a0 : 0≤a) (C0 : 0≤C) (t : θ∈Icc 0 1) (y : ℝ) (k : ℕ) :
    ‖weight a C θ y*(clip C y)^k‖ ≤ Real.exp (a*(2*C))*C^k := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg ..),abs_pow]
  exact mul_le_mul (uniform_weight a0 C0 t y) (pow_le_pow_left₀ (abs_nonneg _) (abs_clip C0 _) k)
    (by positivity) (Real.exp_pos _).le

theorem tilted_integrable (n : ℕ) {C θ : ℝ} (C0 : 0≤C) (t : θ∈Icc 0 1) (k : ℕ) :
    Integrable (fun x => weight (Real.sqrt (dim n)) C θ (radiusZ n x)*(clip C (radiusZ n x))^k) (baseLaw n) := by
  apply Integrable.mono' (integrable_const _)
    ((weight_meas _ _ _ _).mul ((clip_meas _ _).pow_const k)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => uniform_moment_bound (Real.sqrt_nonneg _) C0 t _ k

theorem tilted_continuous (n : ℕ) {C : ℝ} (C0 : 0≤C) (k : ℕ) :
    ContinuousOn (fun θ => tiltedMoment n C θ k) (Icc 0 1) := by
  apply continuousOn_of_dominated
    (fun θ _ => ((weight_meas _ _ _ _).mul ((clip_meas _ _).pow_const k)).aestronglyMeasurable)
    (fun θ t => Filter.Eventually.of_forall fun x => uniform_moment_bound (Real.sqrt_nonneg _) C0 t _ k) (integrable_const _)
  apply Filter.Eventually.of_forall;intro x
  by_cases h : radiusZ n x ≤ C <;> simp [weight,h] <;> fun_prop


theorem tilted_close (n : ℕ) {C : ℝ} (hC : 1≤C) (k : ℕ) (hk : k≤2) :
    |tiltedMoment n C 1 k - ∫ x,radiusZ n x^k ∂baseLaw n| ≤ 18/C := by
  obtain ⟨i1,i2,i4,_,_,v4⟩ := central_statistics n
  have C0 : 0<C := by linarith
  have ik : Integrable (fun x => radiusZ n x^k) (baseLaw n) := by
    interval_cases k
    · simp
    · simpa using i1
    · exact i2
  rw [tiltedMoment,←integral_sub (tilted_integrable n C0.le (by simp) k) ik]
  have cmp := norm_integral_le_of_norm_le (f:=fun x => weight (Real.sqrt (dim n)) C 1 (radiusZ n x)*(clip C (radiusZ n x))^k-(radiusZ n x)^k) (i4.const_mul (2/C))
    (Filter.Eventually.of_forall fun x => clip_error (Real.sqrt_nonneg (dim n)) hC (radiusZ n x) k hk)
  rw [integral_const_mul,v4] at cmp
  apply le_trans cmp
  have hd : 1≤dim n := by simpa only [dim,le_add_iff_nonneg_left] using (Nat.cast_nonneg (α:=ℝ) n)
  have hd0 := dim_pos n
  have h : 6/dim n≤6 := (div_le_iff₀ hd0).mpr (by linarith)
  rw [div_mul_eq_mul_div];exact (div_le_div_iff_of_pos_right C0).mpr (by linarith)

theorem weight_lower {a C θ : ℝ} (a0 : 0≤a) (C0 : 0≤C) (t : θ∈Icc 0 1) (y : ℝ) :
    Real.exp (-(a*C))*weight a C 1 y ≤ weight a C θ y := by
  by_cases hy : y≤C
  · simp only [weight,if_pos hy,one_mul,← Real.exp_add,Real.exp_le_exp]
    have l := (abs_le.mp (abs_clip C0 y)).1
    have b : -C ≤ (1-θ)*clip C y := by
      have := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr t.2)
      nlinarith [mul_nonneg C0 t.1]
    nlinarith [mul_le_mul_of_nonneg_left b a0]
  · simp [weight,hy]

theorem tilted_pos (n : ℕ) {C θ : ℝ} (C0 : 0≤C) (t : θ∈Icc 0 1)
    (h : 0<tiltedMoment n C 1 0) : 0<tiltedMoment n C θ 0 := by
  apply lt_of_lt_of_le (mul_pos (Real.exp_pos (-(Real.sqrt (dim n)*C))) h)
  unfold tiltedMoment;rw [←integral_const_mul]
  apply integral_mono ((tilted_integrable n C0 (by simp) 0).const_mul _) (tilted_integrable n C0 t 0)
  intro x;simpa only [pow_zero,mul_one] using weight_lower (Real.sqrt_nonneg _) C0 t (radiusZ n x)

def scaledVariance (n : ℕ) (C θ : ℝ) :=
  θ^2*(tiltedMoment n C θ 2/tiltedMoment n C θ 0-(tiltedMoment n C θ 1/tiltedMoment n C θ 0)^2)

theorem select_temperature {β : ℝ} (b0 : 0<β) (b1 : β<1) :
    ∃ C : ℝ, 1≤C ∧ ∀ n : ℕ,∃ θ∈Icc (0:ℝ) 1,0<tiltedMoment n C θ 0 ∧ scaledVariance n C θ=β := by
  let C := 180/(1-β)
  have d0 : 0<1-β := by linarith
  have hc : 1≤C := (le_div_iff₀ d0).mpr (by linarith)
  have C0 : 0<C := by linarith
  let e := 18/C
  have he : e=(1-β)/10 := by unfold e C; field_simp;ring
  have e0 : 0<e := by rw [he];positivity
  have e1 : e<1/10 := by rw [he];linarith
  refine ⟨C,hc,?_⟩;intro n
  obtain ⟨_,_,_,v1,v2,_⟩ := central_statistics n
  have bZ := tilted_close n hc 0 (by decide)
  have bM := tilted_close n hc 1 (by decide)
  have bS := tilted_close n hc 2 (by decide)
  simp only [pow_zero,integral_const,smul_eq_mul,probReal_univ,one_mul] at bZ
  simp only [pow_one,v1,sub_zero] at bM
  rw [v2] at bS
  change |_ - 1|≤e at bZ bS
  change |_|≤e at bM
  have zr := abs_le.mp bZ
  have sec := (abs_le.mp bS).1
  let Z := tiltedMoment n C 1 0
  let m := tiltedMoment n C 1 1
  let s := tiltedMoment n C 1 2
  have z0 : 1/2<Z := by dsimp [Z]; linarith
  have z1 : Z≤1 := by
    change (∫ x,_ ∂baseLaw n)≤1
    calc
      _ ≤ ∫ _ : Space n,(1:ℝ) ∂baseLaw n := integral_mono (tilted_integrable n C0.le (by simp) 0) (integrable_const _)
        (fun x => by simpa only [pow_zero,mul_one] using weight_one_le (Real.sqrt_nonneg _) C (radiusZ n x))
      _ = 1 := by simp
  have zp : 0<Z := by linarith
  have spos : 0≤s := by dsimp [s];linarith
  have sd : s≤s/Z := (le_div_iff₀ zp).mpr (by nlinarith [mul_le_mul_of_nonneg_left z1 spos])
  have md : |m/Z|≤2*e := by
    rw [abs_div,abs_of_pos zp];apply (div_le_iff₀ zp).mpr;change |m|≤e at bM
    nlinarith [mul_le_mul_of_nonneg_right z0.le e0.le]
  have md2 : (m/Z)^2≤4*e^2 := by
    have := sq_le_sq' ((abs_le.mp md).1) ((abs_le.mp md).2);nlinarith
  have bhigh : β ≤ scaledVariance n C 1 := by
    change β≤1^2*(s/Z-(m/Z)^2)
    change -(e) ≤ s-1 at sec
    nlinarith [mul_nonneg e0.le (sub_nonneg.mpr e1.le)]
  have zp' (θ : ℝ) (t : θ∈Icc 0 1) := tilted_pos n C0.le t zp
  have con : ContinuousOn (scaledVariance n C) (Icc 0 1) := by
    unfold scaledVariance
    exact (continuousOn_id.pow 2).mul (((tilted_continuous n C0.le 2).div (tilted_continuous n C0.le 0) (fun x h => (zp' x h).ne')).sub
      (((tilted_continuous n C0.le 1).div (tilted_continuous n C0.le 0) (fun x h => (zp' x h).ne')).pow 2))
  obtain ⟨θ,t,hθ⟩ := intermediate_value_Icc zero_le_one con (show β∈Icc (scaledVariance n C 0) (scaledVariance n C 1) from ⟨by simpa [scaledVariance] using b0.le,bhigh⟩)
  exact ⟨θ,t,zp' _ t,hθ⟩

end InformationFluctuations

namespace InformationFluctuations
open MeasureTheory ProbabilityTheory Real Metric Set
open scoped NNReal ENNReal

def candidate (n : ℕ) (C θ : ℝ) (x : Space n) :=
  baseDensity n x * weight (Real.sqrt (dim n)) C θ (radiusZ n x) / tiltedMoment n C θ 0

def information {E : Type*} (ρ : E→ℝ) (x : E) := -Real.log (ρ x)
def standardized {E : Type*} [MeasureSpace E] (ρ : E→ℝ) (x : E) :=
  (information ρ x - ∫ y,information ρ y ∂densityMeasure ρ)/Real.sqrt (variance (information ρ) (densityMeasure ρ))

def RadialLogConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : E→ℝ) : Prop :=
  (∀ x y : E, ‖x‖=‖y‖ → ρ x=ρ y) ∧ ConvexOn ℝ {x | 0<ρ x} (information ρ)

theorem candidate_meas (n : ℕ) (C θ : ℝ) : Measurable (candidate n C θ) :=
  ((baseDensity_measurable n).mul (weight_meas n _ C θ)).div_const _
theorem candidate_nonneg (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) (x : Space n) :
    0≤candidate n C θ x :=
  div_nonneg (mul_nonneg (baseDensity_pos n x).le (weight_nonneg ..)) Z.le

theorem integrate_candidate (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) (g : Space n→ℝ) :
    (∫ x,g x ∂densityMeasure (candidate n C θ)) =
      (∫ x,weight (Real.sqrt (dim n)) C θ (radiusZ n x)*g x ∂baseLaw n)/tiltedMoment n C θ 0 := by
  rw [density_integral (candidate_meas ..) (candidate_nonneg _ Z),baseLaw,
    density_integral (baseDensity_measurable _) (fun x => (baseDensity_pos n x).le),←integral_div]
  congr 1;ext x;unfold candidate;ring

theorem candidate_probability (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) :
    IsProbabilityMeasure (densityMeasure (candidate n C θ)) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := integrate_candidate n Z (fun _ => (1:ℝ))
  have hZ : tiltedMoment n C θ 0 = ∫ x,weight (Real.sqrt (dim n)) C θ (radiusZ n x) ∂baseLaw n := by simp [tiltedMoment]
  rw [hZ] at Z
  simpa [hZ,Z.ne'] using h

theorem weighted_clip (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) (k : ℕ) :
    (∫ x,(clip C (radiusZ n x))^k ∂densityMeasure (candidate n C θ)) =
      tiltedMoment n C θ k/tiltedMoment n C θ 0 := integrate_candidate n Z _

def offset (n : ℕ) (C θ : ℝ) := dim n+Real.log (normalizer n)+Real.log (tiltedMoment n C θ 0)
theorem on_support (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) (x : Space n) :
    0<candidate n C θ x ↔ radiusZ n x≤C := by
  by_cases hx : radiusZ n x ≤ C
  · simp [candidate,weight,hx,div_pos (mul_pos (baseDensity_pos _ _) (Real.exp_pos _)) Z]
  · simp [candidate,weight,hx]

theorem info_at (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) (x : Space n) (hx : radiusZ n x≤C) :
    information (candidate n C θ) x = offset n C θ + (θ*Real.sqrt (dim n))*clip C (radiusZ n x) := by
  have a := Real.sqrt_pos.mpr (dim_pos n)
  have eq : Real.sqrt (dim n)*radiusZ n x=‖x‖-dim n := by unfold radiusZ;field_simp
  simp only [information,candidate,weight,if_pos hx,baseDensity,Real.log_div (mul_ne_zero
    (div_pos (Real.exp_pos _) (normalizer_pos _)).ne' (Real.exp_pos _).ne') Z.ne',
    Real.log_mul (div_pos (Real.exp_pos _) (normalizer_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_div (Real.exp_pos _).ne' (normalizer_pos _).ne', Real.log_exp, offset]
  linarith only [eq]

theorem info_ae (n : ℕ) {C θ : ℝ} (Z : 0<tiltedMoment n C θ 0) :
    information (candidate n C θ) =ᵐ[densityMeasure (candidate n C θ)]
      fun x => offset n C θ + (θ*Real.sqrt (dim n))*clip C (radiusZ n x) := by
  apply (ae_withDensity_iff (candidate_meas n C θ).real_toNNReal.coe_nnreal_ennreal).mpr
  filter_upwards with x hx
  apply info_at _ Z _ ((on_support _ Z _).mp _)
  by_contra! h
  have eq := le_antisymm h (candidate_nonneg n Z x)
  simp [eq] at hx

theorem candidate_radial_concave (n : ℕ) {C θ : ℝ} (hC : 0≤C) (t : 0≤θ) (Z : 0<tiltedMoment n C θ 0) :
    RadialLogConcave (candidate n C θ) := by
  have a := Real.sqrt_pos.mpr (dim_pos n)
  let A := {x : Space n | 0<candidate n C θ x}
  have ball_eq : A=closedBall 0 (dim n+C*Real.sqrt (dim n)) := by
    ext x;change (0<candidate n C θ x) ↔ _
    rw [on_support n Z,mem_closedBall,dist_zero_right]
    unfold radiusZ;rw [div_le_iff₀ a];constructor <;> intro h <;> linarith
  have cv : Convex ℝ A := by rw [ball_eq]; exact convex_closedBall _ _
  refine ⟨fun x y h => by simp [candidate,baseDensity,radiusZ,h],?_⟩
  let f := fun x : Space n => max (-C) ((‖x‖-dim n)/Real.sqrt (dim n))
  have c1 : ConvexOn ℝ A (fun x : Space n => (‖x‖-dim n)/Real.sqrt (dim n)) := by
    have hp := (convexOn_norm cv).add_const (-dim n)
    convert hp.smul (inv_nonneg.mpr a.le) using 1; ext x; simp [sub_eq_add_neg,div_eq_inv_mul]
  have cf : ConvexOn ℝ A f := (convexOn_const (-C) cv).sup c1
  apply ((convexOn_const (offset n C θ) cv).add (cf.smul (mul_nonneg t a.le))).congr
  intro x hx
  have H := (on_support n Z x).mp hx
  rw [info_at n Z x H]
  change _ + _*max (-C) (radiusZ n x)=_+_*clip C (radiusZ n x)
  unfold clip;rw [min_eq_right (max_le (by linarith) H)]

end InformationFluctuations

namespace InformationFluctuations
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

theorem exact_variance (n : ℕ) {C θ : ℝ} (C0 : 0≤C) (Z : 0<tiltedMoment n C θ 0) :
    variance (information (candidate n C θ)) (densityMeasure (candidate n C θ)) = dim n*scaledVariance n C θ := by
  let ν := densityMeasure (candidate n C θ)
  let z := fun x : Space n => clip C (radiusZ n x)
  letI : IsProbabilityMeasure ν := candidate_probability n Z
  have mz : AEStronglyMeasurable z ν := (clip_meas n C).aestronglyMeasurable
  have lp : MemLp z 2 ν := mz |> fun h => MemLp.of_bound h C (Filter.Eventually.of_forall fun x => abs_clip C0 _)
  have e1 : (∫ x,z x ∂ν) = tiltedMoment n C θ 1 / tiltedMoment n C θ 0 := by simpa [ν,z] using weighted_clip n Z 1
  have e2 : (∫ x,(z^2) x ∂ν) = tiltedMoment n C θ 2 / tiltedMoment n C θ 0 := weighted_clip n Z 2
  change variance _ ν=_
  rw [variance_congr (info_ae n Z),variance_const_add (mz.const_mul _) _,variance_const_mul,variance_eq_sub lp,e1,e2]
  unfold scaledVariance;rw [mul_pow,Real.sq_sqrt (dim_pos n).le];ring

theorem bounded_standardized (n : ℕ) {β C θ : ℝ} (b : 0<β) (C0 : 0≤C)
    (t : θ∈Icc 0 1) (Z : 0<tiltedMoment n C θ 0) (eq : scaledVariance n C θ=β) :
    ∀ᵐ x ∂densityMeasure (candidate n C θ), standardized (candidate n C θ) x ≤ 2*C/Real.sqrt β := by
  let ν := densityMeasure (candidate n C θ)
  let z := fun x : Space n => clip C (radiusZ n x)
  let a := Real.sqrt (dim n)
  letI : IsProbabilityMeasure ν := candidate_probability n Z
  have mz : AEStronglyMeasurable z ν := (clip_meas n C).aestronglyMeasurable
  have lp : MemLp z 2 ν := MemLp.of_bound mz C (Filter.Eventually.of_forall fun x => abs_clip C0 _)
  have iz := lp.integrable one_le_two
  have im : |∫ x,z x ∂ν|≤C := by
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=ν) (f:=z) (C:=C)
      (Filter.Eventually.of_forall fun x => abs_clip C0 _)
  have ai := info_ae n Z
  have mean := integral_congr_ae ai
  change (∫ x,information (candidate n C θ) x ∂ν) =
    ∫ x,offset n C θ + (θ*a)*z x ∂ν at mean
  rw [integral_add (integrable_const _) (iz.const_mul _),integral_const_mul] at mean
  simp only [integral_const,probReal_univ,one_smul] at mean
  have va := exact_variance n C0 Z
  filter_upwards [ai] with x hx
  unfold standardized
  rw [hx,mean,va,eq,Real.sqrt_mul (dim_pos n).le]
  change (offset n C θ + θ*a*z x - (offset n C θ + θ*a*(∫ x,z x ∂ν)))/(a*Real.sqrt β) ≤ _
  have ap : 0<a := Real.sqrt_pos.mpr (dim_pos n)
  have bp := Real.sqrt_pos.mpr b
  have zb := (abs_le.mp (abs_clip C0 (radiusZ n x))).2
  change z x≤C at zb
  have hmean := (abs_le.mp im).1
  have cc : θ*(z x-∫ x,z x ∂ν)≤2*C := by
    have hdiff : z x-(∫ x,z x ∂ν)≤2*C := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hdiff t.1,mul_le_mul_of_nonneg_right t.2 C0]
  apply (div_le_div_iff₀ (mul_pos ap bp) bp).mpr
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc ap.le) bp.le]

theorem gaussian_upper_tail (M : ℝ) : 0<(gaussianReal 0 1).real (Ioi M) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hh := gaussianReal_absolutelyContinuous' (0:ℝ) (v:=1) one_ne_zero h
  simpa using hh

/-- A single threshold and positive CDF gap work simultaneously in every positive dimension. -/
theorem exact_counterexamples {β : ℝ} (b0 : 0<β) (b1 : β<1) :
    ∃ M ε : ℝ, 0<ε ∧ ∀ n : ℕ,∃ ρ : Space n→ℝ,
      Measurable ρ ∧ (∀ x,0≤ρ x) ∧ IsProbabilityMeasure (densityMeasure ρ) ∧ RadialLogConcave ρ ∧
      variance (information ρ) (densityMeasure ρ)=β*dim n ∧
      (gaussianReal 0 1).real (Iic M)+ε ≤ (densityMeasure ρ).real {x | standardized ρ x ≤ M} := by
  obtain ⟨C,hC,H⟩ := select_temperature b0 b1
  let M := 2*C/Real.sqrt β
  refine ⟨M,(gaussianReal 0 1).real (Ioi M),gaussian_upper_tail _,?_⟩
  intro n
  obtain ⟨θ,t,Z,eq⟩ := H n
  let ρ := candidate n C θ
  letI : IsProbabilityMeasure (densityMeasure ρ) := candidate_probability n Z
  have C0 : 0≤C := by linarith
  refine ⟨ρ,candidate_meas ..,candidate_nonneg n Z,inferInstance,candidate_radial_concave n C0 t.1 Z,
    by rw [exact_variance _ C0 Z,eq,mul_comm],?_⟩
  have ms : Measurable (standardized ρ) := by
    unfold standardized information;exact ((candidate_meas ..).log.neg.sub_const _).div_const _
  have hprob : densityMeasure ρ {x | standardized ρ x ≤ M}=1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_le ms measurable_const)).mp (bounded_standardized n b0 C0 t Z eq)
  have hsum := measureReal_add_measureReal_compl (μ:=gaussianReal 0 1) (measurableSet_Iic (a:=M))
  rw [compl_Iic,probReal_univ] at hsum
  have eq1 : (densityMeasure ρ).real {x | standardized ρ x ≤ M}=1 := by rw [Measure.real,hprob,ENNReal.toReal_one]
  rw [eq1];exact hsum.le

end InformationFluctuations
