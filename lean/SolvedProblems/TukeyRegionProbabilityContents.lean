module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

section
namespace StableRegionLaws
open MeasureTheory Set Real ProbabilityTheory

def reciprocalShift (a x : ℝ) := x-a/x
def shiftedGaussian (a x : ℝ) := exp (-(reciprocalShift a x)^2)

theorem shift_image {a : ℝ} (ha : 0<a) : reciprocalShift a '' Ioi 0=univ := by
  apply eq_univ_of_forall
  intro y
  have pos : 0<y^2+4*a := by positivity
  have sqr := Real.sq_sqrt pos.le
  have less : -y<√(y^2+4*a) := by nlinarith [Real.sqrt_nonneg (y^2+4*a)]
  let x := (y+√(y^2+4*a))/2
  have hx : 0<x := by dsimp [x]; linarith
  refine ⟨x,hx,?_⟩
  unfold reciprocalShift
  field_simp [hx.ne']
  dsimp [x]; nlinarith

theorem shift_inj {a : ℝ} (ha : 0<a) : InjOn (reciprocalShift a) (Ioi 0) := by
  apply StrictMonoOn.injOn
  intro x hx y hy h
  exact sub_lt_sub h (div_lt_div_of_pos_left ha hx h)

theorem shift_deriv {a x : ℝ} (hx : 0<x) : HasDerivAt (reciprocalShift a) (1+a/x^2) x := by
  convert (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne') using 1 <;> first | rfl | (simp only [id, mul_one, zero_mul,zero_sub]; ring)

theorem reflection_data {a : ℝ} (ha : 0<a) :
    (fun x : ℝ => a/x) '' Ioi 0=Ioi 0 ∧ InjOn (fun x : ℝ => a/x) (Ioi 0) ∧
    ∀ x ∈ Ioi 0,HasDerivWithinAt (fun t : ℝ => a/t) (-(a/x^2)) (Ioi 0) x := by
  refine ⟨?_,fun x hx y hy h => ?_,fun x hx => ?_⟩
  · ext y; constructor
    · rintro ⟨x,hx,rfl⟩; exact div_pos ha hx
    · intro hy
      exact ⟨a/y,div_pos ha hy,by field_simp⟩
  · field_simp [hx.ne',hy.ne'] at h; nlinarith
  · convert ((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne').hasDerivWithinAt using 1 <;> first | rfl | (simp only [id, mul_one,zero_mul,zero_sub]; ring)

theorem shift_reflect {a x : ℝ} (ha : 0<a) (hx : 0<x) : shiftedGaussian a (a/x)=shiftedGaussian a x := by
  unfold shiftedGaussian reciprocalShift
  rw [show a/(a/x)=x by field_simp]
  congr 2; ring

theorem two_shifted_integral {a : ℝ} (ha : 0<a) : 2*(∫ x in Ioi 0,shiftedGaussian a x)=√π := by
  let g := shiftedGaussian a
  have hi : IntegrableOn g (Ioi 0) := by
    have der := fun (x : ℝ) (hx : x∈Ioi 0) => (shift_deriv (a:=a) hx).hasDerivWithinAt (s:=Ioi 0)
    have im := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi der (shift_inj ha)
      (fun y : ℝ => exp (-y^2))
    rw [shift_image ha,integrableOn_univ] at im
    have ig : Integrable (fun y : ℝ => exp (-y^2)) := by simpa using integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
    apply (im.mp ig).mono' (by change AEStronglyMeasurable (fun y : ℝ => exp (-(y-a/y)^2)) _; fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with x hx
    have h : 0≤a/x^2 := by positivity
    simp [g,shiftedGaussian,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤1+a/x^2),abs_of_pos (exp_pos _)]
    nlinarith [mul_nonneg h (exp_pos (-(reciprocalShift a x)^2)).le]
  obtain ⟨rim,rin,rder⟩ := reflection_data ha
  have eq : (∫ x in Ioi 0,g x)=∫ x in Ioi 0,(a/x^2)*g x := by
    have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi rder rin g
    rw [rim] at H
    refine H.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ)≤a/x^2),smul_eq_mul]
    exact congrArg _ (shift_reflect ha hx)
  have hw : IntegrableOn (fun x => (a/x^2)*g x) (Ioi 0) := by
    have im := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi rder rin g
    rw [rim] at im
    apply (im.mp hi).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with x hx
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ)≤a/x^2),smul_eq_mul]
    exact congrArg _ (shift_reflect ha hx)
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun (x : ℝ) (hx : x∈Ioi 0) => (shift_deriv (a:=a) hx).hasDerivWithinAt (s:=Ioi 0)) (shift_inj ha) (fun y : ℝ => exp (-y^2))
  rw [shift_image ha,setIntegral_univ,show (∫ y : ℝ,exp (-y^2))=√π by simpa using integral_gaussian 1] at H
  have H' : (∫ x in Ioi 0,g x + (a/x^2)*g x)=√π := by
    rw [H]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change g x+_ = |1+a/x^2| • g x
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤1+a/x^2),smul_eq_mul]; ring
  rw [integral_add hi hw,←eq] at H'; linarith

theorem gaussian_reciprocal_integral {a : ℝ} (ha : 0≤a) :
    2*(∫ x in Ioi 0,exp (-x^2-a^2/x^2))=√π*exp (-2*a) := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa using congrArg (fun t : ℝ => 2*t) (integral_gaussian_Ioi 1) |>.trans (by simp; ring)
  have e (x : ℝ) (hx : x∈Ioi 0) : exp (-x^2-a^2/x^2)= exp (-2*a)*shiftedGaussian a x := by
    rw [shiftedGaussian,←Real.exp_add]; congr 1; unfold reciprocalShift; field_simp [hx.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  linarith [congrArg (fun t : ℝ => exp (-2*a)*t) (two_shifted_integral ha)]

end StableRegionLaws
end

section
namespace StableRegionLaws
open MeasureTheory Set Real
open scoped ENNReal Nat

def halfNormal : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  (fun z : ℝ => ENNReal.ofReal ((2/√π)*exp (-z^2)))

theorem halfNormal_int (f : ℝ → ℝ) : (∫ z,f z ∂halfNormal)=(2/√π)*∫ z in Ioi 0,exp (-z^2)*f z := by
  rw [halfNormal,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae; filter_upwards with z
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_assoc]

instance : IsProbabilityMeasure halfNormal := by
  constructor
  rw [halfNormal,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ => by positivity),integral_const_mul]
  · have val := integral_gaussian_Ioi 1
    simp only [neg_one_mul,div_one] at val
    rw [val]
    rw [show 2/√π*(√π/2)=1 by field_simp,ENNReal.ofReal_one]
  · apply Integrable.const_mul
    simpa [IntegrableOn] using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one).integrableOn (s:=Ioi 0)

def precision (z : ℝ) := if z=0 then 1 else 4*z^2
theorem precision_pos (z : ℝ) : 0<precision z := by unfold precision; split_ifs with h <;> positivity
@[fun_prop] theorem precision_meas : Measurable precision := by
  unfold precision
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)

theorem levy_laplace {s : ℝ} (hs : 0≤s) : (∫ z,exp (-(s/precision z)) ∂halfNormal)=exp (-√s) := by
  rw [halfNormal_int]
  have equ (z : ℝ) (hz : z∈Ioi 0) : exp (-z^2)*exp (-(s/precision z))=exp (-z^2-(√s/2)^2/z^2) := by
    rw [precision,if_neg hz.ne',←exp_add]; congr 1; field_simp [hz.ne']; nlinarith [sq_sqrt hs]
  rw [setIntegral_congr_fun measurableSet_Ioi equ]
  have h := gaussian_reciprocal_integral (a:=√s/2) (by positivity)
  rw [show -2*(√s/2)= -√s by ring] at h
  generalize (∫ x in Ioi 0,exp (-x^2-(√s/2)^2/x^2))=v at *
  field_simp
  linarith

theorem precision_moment (d : ℕ) : (∫ z,(precision z)^d ∂halfNormal)=(2:ℝ)^d * ((2*d-1)‼ : ℕ) := by
  rw [halfNormal_int]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(2*d:ℕ)) (b:=1) (by norm_num) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) (by norm_num)
  simp only [one_rpow,one_mul,neg_one_mul,rpow_two,rpow_natCast] at h
  have eq (z : ℝ) (hz : z∈Ioi 0) : exp (-z^2)*(precision z)^d=(4:ℝ)^d*(z^(2*d)*exp (-z^2)) := by
    simp only [precision,if_neg hz.ne',mul_pow,pow_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_const_mul,h,show ((2*d:ℕ)+1:ℝ)/2=d+1/2 by push_cast; ring,
    Gamma_nat_add_half]
  rw [show (4:ℝ)^d=2^d*2^d by rw [←mul_pow]; norm_num]
  field_simp <;> ring

theorem precision_moment_int (d : ℕ) : Integrable (fun z => (precision z)^d) halfNormal := by
  apply Integrable.of_integral_ne_zero
  rw [precision_moment]
  positivity

end StableRegionLaws
end

section
namespace StableRegionDepth
open MeasureTheory Set Real
open scoped NNReal ENNReal
abbrev Space (d : ℕ) := Fin d → ℝ
def dot {d : ℕ} (u x : Space d) := ∑ i,u i*x i
def cut {d : ℕ} (u x : Space d) := {y : Space d | dot u y≤dot u x}
def depth {d : ℕ} (P : Measure (Space d)) (x : Space d) := sInf {m : ℝ | ∃ u : Space d, u≠0 ∧ m=P.real (cut u x)}
def oneScale {d : ℕ} (u : Space d) := ∑ i,|u i|
def halfScale {d : ℕ} (u : Space d) := (∑ i,√|u i|)^2
def axis {d : ℕ} (i : Fin d) (r : ℝ) : Space d := Pi.single i r

theorem coord_max {d : ℕ} (hd : 0<d) (x : Space d) : ∃ i, |x i|=‖x‖ := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨i,_,maximal⟩ := Finset.univ.exists_max_image (fun i => |x i|) Finset.univ_nonempty
  exact ⟨i,le_antisymm (norm_le_pi_norm x i) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => maximal j (Finset.mem_univ _))⟩

theorem dot_bound {d : ℕ} (u x : Space d) : |dot u x|≤oneScale u*‖x‖ := by
  unfold dot oneScale
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)

theorem scale_le {d : ℕ} (u : Space d) : oneScale u≤halfScale u := by
  have h (s : Finset (Fin d)) : (∑ i ∈ s,|u i|)≤(∑ i ∈ s,√|u i|)^2 := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      nlinarith [sq_sqrt (abs_nonneg (u i)),mul_nonneg (sqrt_nonneg |u i|) (Finset.sum_nonneg (fun j (_ : j∈s) => sqrt_nonneg |u j|))]
  exact h _

theorem scale_pos {d : ℕ} {u : Space d} (nz : u≠0) : 0<oneScale u := by
  obtain ⟨i,hi⟩ : ∃ i,u i≠0 := by by_contra! h; exact nz (funext h)
  exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i))

theorem axis_values {d : ℕ} (i : Fin d) {r : ℝ} (hr : |r|=1) (x : Space d) :
    axis i r≠0 ∧ dot (axis i r) x=r*x i ∧ oneScale (axis i r)=1 ∧ halfScale (axis i r)=1 := by
  have nz : r ≠ 0 := by rintro rfl; norm_num at hr
  have single (g : ℝ → ℝ) (g0 : g 0=0) : (∑ j,g (axis i r j))=g r := by
    rw [Finset.sum_eq_single i]
    · simp [axis]
    · intro j _ ne; simp [axis,Pi.single_eq_of_ne ne,g0]
    · simp
  refine ⟨fun h => nz (by simpa [axis] using congrFun h i),?_,(single abs (abs_zero)).trans hr,?_⟩
  · unfold dot
    rw [Finset.sum_eq_single i]
    · simp [axis]
    · intro j _ ne; simp [axis,Pi.single_eq_of_ne ne]
    · simp
  · unfold halfScale
    rw [single (fun t => √|t|) (by simp),hr]; norm_num

theorem scoring_direction {d : ℕ} (hd : 0<d) (x : Space d) : ∃ u : Space d, u≠0 ∧
    dot u x= -‖x‖ ∧ oneScale u=1 ∧ halfScale u=1 := by
  obtain ⟨i,hi⟩ := coord_max hd x
  by_cases hx : 0≤x i
  · obtain ⟨h0,h1,h2,h3⟩ := axis_values i (r:= -1) (by norm_num) x
    exact ⟨_,h0,by rw [h1,←hi,abs_of_nonneg hx]; ring,h2,h3⟩
  · obtain ⟨h0,h1,h2,h3⟩ := axis_values i (r:=1) (by norm_num) x
    exact ⟨_,h0,by rw [h1,←hi,abs_of_neg (lt_of_not_ge hx)]; ring,h2,h3⟩

theorem ratio_bound {d : ℕ} (x : Space d) {u : Space d} (nz : u≠0) {a : ℝ} (dom : oneScale u≤a) :
    -‖x‖ ≤ dot u x/a := by
  rw [le_div_iff₀ ((scale_pos nz).trans_le dom)]
  have lower := (abs_le.mp (dot_bound u x)).1
  nlinarith [mul_le_mul_of_nonneg_right dom (norm_nonneg x)]

def mix {d : ℕ} (a b : ℝ≥0) (P Q : Measure (Space d)) := a • P+b • Q

theorem mix_mass {d : ℕ} (a b : ℝ≥0) (P Q : Measure (Space d)) [IsFiniteMeasure P] [IsFiniteMeasure Q] (s : Set (Space d)) :
    (mix a b P Q).real s=a*P.real s+b*Q.real s := by
  rw [mix,measureReal_add_apply]
  simp [measureReal_def,Measure.smul_apply,NNReal.smul_def,ENNReal.toReal_mul]

theorem depth_from_projections {d : ℕ} (hd : 0<d) (P Q : Measure (Space d)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (F : ℝ → ℝ) (inc : Monotone F)
    (projP : ∀ u : Space d, u≠0 → ∀ x,P.real (cut u x)=F (dot u x/oneScale u))
    (projQ : ∀ u : Space d, u≠0 → ∀ x,Q.real (cut u x)=F (dot u x/halfScale u))
    (a b : ℝ≥0) (ab : a+b=1) (x : Space d) : depth (mix a b P Q) x=F (-‖x‖) := by
  have sum : (a:ℝ)+(b:ℝ)=1 := by exact_mod_cast ab
  have valid (u : Space d) (nz : u≠0) : F (-‖x‖)≤(mix a b P Q).real (cut u x) := by
    rw [mix_mass,projP _ nz,projQ _ nz]
    have p := mul_le_mul_of_nonneg_left (inc (ratio_bound x nz le_rfl)) a.coe_nonneg
    have q := mul_le_mul_of_nonneg_left (inc (ratio_bound x nz (scale_le u))) b.coe_nonneg
    nlinarith [congrArg (fun t : ℝ => t*F (-‖x‖)) sum]
  obtain ⟨u,nz,hu,hp,hq⟩ := scoring_direction hd x
  have equals : F (-‖x‖)=(mix a b P Q).real (cut u x) := by
    rw [mix_mass,projP _ nz,projQ _ nz,hu,hp,hq,div_one,←add_mul,sum,one_mul]
  apply IsLeast.csInf_eq
  exact ⟨⟨u,nz,equals⟩,fun _ ⟨v,hv,h⟩ => h ▸ valid v hv⟩

theorem depth_region_cube {d : ℕ} (M : Measure (Space d)) {F : ℝ → ℝ} (inc : StrictMono F)
    (h : ∀ x,depth M x=F (-‖x‖)) (r : ℝ) : {x | F (-r)≤depth M x} = Metric.closedBall 0 r := by
  ext x; simp [h,inc.le_iff_le,Metric.mem_closedBall,dist_zero_right]

end StableRegionDepth
end

section
namespace StableRegionLaws
open MeasureTheory ProbabilityTheory Set Complex
open scoped FourierTransform
def spectral (t : ℝ) : ℂ := (Real.exp (-2*Real.pi*|t|) : ℝ)

theorem spectral_int : Integrable spectral := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  have plus : EqOn spectral (fun t : ℝ => exp ((-a : ℂ)*t)) (Ioi 0) := by
    intro t ht; simp [spectral,a,abs_of_pos ht,Complex.ofReal_exp]
  have minus : EqOn spectral (fun t : ℝ => exp ((a : ℂ)*t)) (Iic 0) := by
    intro t ht; simp [spectral,a,abs_of_nonpos ht,Complex.ofReal_exp]
  apply (integrableOn_univ.mp ?_)
  rw [←Ioi_union_Iic (a:=0),integrableOn_union]
  refine ⟨(integrableOn_congr_fun plus measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi ?_ _),
    (integrableOn_congr_fun minus measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic ?_ _)⟩ <;> simp [ha]

theorem cauchy_spectral (w : ℝ) : 𝓕 spectral w = (cauchyPDFReal 0 1 w : ℝ) := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  let h := fun t : ℝ => exp ((↑(-2*Real.pi*t*w))*I) • spectral t
  let A := (a:ℂ)*(1-w*I)
  let B := -(a:ℂ)*(1+w*I)
  have pa : 0<A.re := by simpa [A] using ha
  have pb : B.re<0 := by simpa [B] using (neg_neg_of_pos ha)
  have ip (t : ℝ) (ht : t∈Ioi 0) : h t=exp (B*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_pos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold B a; push_cast; ring
  have im (t : ℝ) (ht : t∈Iic 0) : h t=exp (A*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_nonpos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold A a; push_cast; ring
  have hi : Integrable h := by
    apply integrableOn_univ.mp
    rw [←Ioi_union_Iic (a:=0),integrableOn_union]
    exact ⟨(integrableOn_congr_fun ip measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi pb _),
      (integrableOn_congr_fun im measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic pa _)⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t,h t)=_
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,setIntegral_congr_fun measurableSet_Ioi ip,
    setIntegral_congr_fun measurableSet_Iic im,integral_exp_mul_complex_Ioi pb,integral_exp_mul_complex_Iic pa]
  have hA : A≠0 := fun e => by rw [e] at pa; exact lt_irrefl 0 pa
  have hB : B≠0 := fun e => by rw [e] at pb; exact lt_irrefl 0 pb
  have hw : (w:ℂ)^2+1 ≠ 0 := by exact_mod_cast (by positivity : w^2+1≠0)
  simp only [ofReal_zero,mul_zero,exp_zero,cauchyPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow,ofReal_mul,ofReal_inv,ofReal_add,ofReal_pow,ofReal_one]
  field_simp [hA,hB,hw,Real.pi_ne_zero]
  unfold A B a; push_cast
  ring_nf; simp [I_sq] <;> ring

theorem char_cauchy (t : ℝ) : charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|) : ℝ) := by
  let f := fun x : ℝ => (cauchyPDFReal 0 1 x : ℂ)
  have ff : 𝓕 spectral=f := funext cauchy_spectral
  have if' : Integrable f := (integrable_cauchyPDFReal 0).ofReal
  have cont : Continuous spectral := by unfold spectral; fun_prop
  have inv := congrFun (cont.fourierInv_fourier_eq spectral_int (ff ▸ if')) (t/(2*Real.pi))
  rw [ff,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at inv
  rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ,exp (↑(-2*Real.pi*x* -(t/(2*Real.pi))) * I) • f x := by
      apply integral_congr_ae; filter_upwards with x
      rw [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos _ one_ne_zero x).le]
      simp only [f,Complex.real_smul,smul_eq_mul]
      have e : -2*Real.pi*x* -(t/(2*Real.pi))=t*x := by field_simp
      rw [e]; push_cast; ring_nf
    _ = spectral (t/(2*Real.pi)) := inv
    _ = _ := by
      unfold spectral
      rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
      congr 2; field_simp

end StableRegionLaws
end

section
namespace StableRegionLaws
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory Real
open scoped ENNReal

section Mixture
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m] {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {K : ℝ → X → ℝ}

theorem kernel_integrable (meas : Measurable (Function.uncurry K)) (pos : ∀ z x,0≤K z x)
    (unit : ∀ z,∫ x,K z x ∂m=1) : Integrable (Function.uncurry K) (ν.prod m) := by
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  refine ⟨.of_forall fun z => Integrable.of_integral_ne_zero (by simpa [unit] : (∫ x,K z x ∂m)≠0),?_⟩
  simp only [Function.uncurry_apply_pair,Real.norm_eq_abs, abs_of_nonneg (pos _ _),unit]
  exact integrable_const _

theorem mixture_unit (meas : Measurable (Function.uncurry K)) (pos : ∀ z x,0≤K z x)
    (unit : ∀ z,∫ x,K z x ∂m=1) : (∫ x,∫ z,K z x ∂ν ∂m)=1 := by
  rw [←integral_integral_swap (kernel_integrable meas pos unit)]
  simp [unit]

theorem mixture_cf (meas : Measurable (Function.uncurry K)) (pos : ∀ z x,0≤K z x)
    (unit : ∀ z,∫ x,K z x ∂m=1) (g : X → ℂ) (gm : Measurable g) (gn : ∀ x,‖g x‖=1) :
    (∫ x,g x*↑(∫ z,K z x ∂ν) ∂m)=∫ z,∫ x,g x*(K z x : ℂ) ∂m ∂ν := by
  simp_rw [←integral_complex_ofReal,←integral_const_mul]
  apply Eq.symm
  apply integral_integral_swap
  apply (kernel_integrable meas pos unit).mono'
  · exact ((gm.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp meas)).aestronglyMeasurable
  · refine ae_of_all _ fun ⟨z,x⟩ => ?_
    simp [gn,abs_of_nonneg (pos z x)]

def densityLaw (m : Measure X) (f : X → ℝ) := m.withDensity (fun x => ENNReal.ofReal (f x))

theorem density_prob {f : X → ℝ} (nn : ∀ x,0≤f x) (mass : ∫ x,f x ∂m=1) : IsProbabilityMeasure (densityLaw m f) := by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (by rw [mass]; norm_num)) (.of_forall nn),mass,ENNReal.ofReal_one]

theorem density_test {f : X → ℝ} (fm : Measurable f) (nn : ∀ x,0≤f x) (g : X → ℂ) :
    (∫ x,g x ∂densityLaw m f) = ∫ x,g x*(f x : ℂ) ∂m := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => ENNReal.ofReal (f x)) by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae; filter_upwards with x
  simp [ENNReal.toReal_ofReal (nn x),Complex.real_smul,mul_comm]

theorem density_mass {f : X → ℝ} (int : Integrable f m) (nn : ∀ x,0≤f x) {S : Set X} (ms : MeasurableSet S) :
    (densityLaw m f).real S=∫ x in S,f x ∂m := by
  rw [measureReal_def,densityLaw,withDensity_apply _ ms,←ofReal_integral_eq_lintegral_ofReal int.integrableOn (.of_forall nn),
    ENNReal.toReal_ofReal (integral_nonneg nn)]

end Mixture

def phase (y : ℝ) : ℂ := Complex.exp ((y:ℂ)*Complex.I)
theorem phase_norm (y : ℝ) : ‖phase y‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by simp [phase,add_mul,Complex.exp_add]
theorem phase_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) : phase (∑ i ∈ s,w i)=∏ i ∈ s,phase (w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [phase]
  | insert i s h ih => simp [h,phase_add,ih]

def scalarKernel (a x : ℝ) := a*cauchyPDFReal 0 1 (a*x)
theorem scalar_pos {a : ℝ} (ha : 0<a) (x : ℝ) : 0<scalarKernel a x := mul_pos ha (cauchyPDF_pos 0 one_ne_zero _)
theorem scalar_unit {a : ℝ} (ha : 0<a) : (∫ x,scalarKernel a x)=1 := by
  unfold scalarKernel
  rw [integral_const_mul,integral_comp_mul_left,integral_cauchyPDFReal_eq_one _ one_ne_zero,abs_of_pos (inv_pos.mpr ha),smul_eq_mul]
  field_simp

theorem scalar_cf {a : ℝ} (ha : 0<a) (t : ℝ) : (∫ x,phase (t*x)*(scalarKernel a x : ℂ))=(exp (-|t|/a) : ℝ) := by
  let g := fun y : ℝ => phase ((t/a)*y) * (cauchyPDFReal 0 1 y : ℂ)
  have h : (∫ y,g y) = (exp (-|t/a|) : ℝ) := by
    have cf := char_cauchy (t/a)
    rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at cf
    refine Eq.trans (integral_congr_ae ?_) cf
    filter_upwards with y
    simp [g,phase,cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le,Complex.real_smul,mul_comm,mul_left_comm,mul_assoc]
  have eq (x : ℝ) : phase (t*x)*(scalarKernel a x : ℂ)=(a:ℂ)*g (a*x) := by
    simp only [g,scalarKernel,Complex.ofReal_mul,show t/a*(a*x)=t*x by field_simp]
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_comp_mul_left,h,abs_of_pos (inv_pos.mpr ha),Complex.real_smul,abs_div,abs_of_pos ha]
  push_cast; field_simp [ha.ne',Complex.ofReal_ne_zero.mpr ha.ne']

end StableRegionLaws
end

section
namespace StableDensityJets
open Set MeasureTheory Real
open scoped ContDiff Topology
abbrev Space (d : ℕ) := Fin d → ℝ

def angleJet : ℕ → ℝ → ℝ
  | 0 => fun a => cos a ^ 2
  | n+1 => fun a => cos a ^ 2 * deriv (angleJet n) a

theorem angle_smooth (n : ℕ) : ContDiff ℝ ∞ (angleJet n) := by
  induction n with
  | zero => exact contDiff_cos.pow 2
  | succ n h => exact (contDiff_cos.pow 2).mul (contDiff_infty_iff_deriv.mp h).2

def jet (n : ℕ) (x : ℝ) := angleJet n (arctan x)
theorem jet_zero (x : ℝ) : jet 0 x = (1+x^2)⁻¹ := by simp [jet,angleJet,cos_sq_arctan,one_div]
theorem jet_deriv (n : ℕ) (x : ℝ) : HasDerivAt (jet n) (jet (n+1) x) x := by
  have h := ((angle_smooth n).differentiable (by simp) (arctan x)).hasDerivAt.comp x (hasDerivAt_arctan x)
  rw [show jet (n+1) x = deriv (angleJet n) (arctan x)*(1/(1+x^2)) by simp [jet,angleJet,cos_sq_arctan,mul_comm]]
  exact h
theorem jet_cont (n : ℕ) : Continuous (jet n) := continuous_iff_continuousAt.mpr fun x => (jet_deriv n x).continuousAt
theorem bound_exists (n : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ x,|jet n x|≤C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:= -(π/2)) (b:=π/2)).exists_bound_of_continuousOn (angle_smooth n).continuous.continuousOn
  exact ⟨max C 0,le_max_right ..,fun x => (hC (arctan x) ⟨(neg_pi_div_two_lt_arctan x).le,(arctan_lt_pi_div_two x).le⟩).trans (le_max_left ..)⟩
def bound (n : ℕ) := (bound_exists n).choose
theorem bound_nn (n : ℕ) : 0≤bound n := (bound_exists n).choose_spec.1
theorem jet_le (n : ℕ) (x : ℝ) : |jet n x|≤bound n := (bound_exists n).choose_spec.2 x

def term {d : ℕ} (p : ℝ → ℝ) (c : ℕ) (j : Fin d → ℕ) (x : Space d) (z : ℝ) := (p z)^c*∏ i,jet (j i) (p z*x i)
def cap {d : ℕ} (p : ℝ → ℝ) (c : ℕ) (j : Fin d → ℕ) (z : ℝ) := (p z)^c*∏ i,bound (j i)
def inc {d : ℕ} (j : Fin d → ℕ) (i : Fin d) := Function.update j i (j i+1)
def coeff {d : ℕ} (i : Fin d) : Space d →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem term_bound {d : ℕ} (p : ℝ → ℝ) (pn : ∀ z,0≤p z) (c : ℕ) (j : Fin d → ℕ) (x : Space d) (z : ℝ) :
    ‖term p c j x z‖≤cap p c j z := by
  simp only [term,cap,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (pn _),Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => jet_le (j i) _)) (pow_nonneg (pn _) _)

theorem term_meas {d : ℕ} {p : ℝ → ℝ} (pm : Measurable p) (c : ℕ) (j : Fin d → ℕ) (x : Space d) :
    Measurable (term p c j x) := by
  apply (pm.pow_const _).mul
  exact Finset.measurable_prod _ (fun i _ => (jet_cont _).measurable.comp (pm.mul_const _))

theorem term_cont {d : ℕ} (p : ℝ → ℝ) (c : ℕ) (j : Fin d → ℕ) (z : ℝ) : Continuous (fun x => term p c j x z) :=
  continuous_const.mul (continuous_finsetProd _ (fun i _ => (jet_cont _).comp (continuous_const.mul (continuous_apply i))))

theorem term_int {d : ℕ} {p : ℝ → ℝ} {μ : Measure ℝ} (pm : Measurable p) (pn : ∀ z,0≤p z) (mom : ∀ n : ℕ,Integrable (fun z => (p z)^n) μ)
    (c : ℕ) (j : Fin d → ℕ) (x : Space d) : Integrable (term p c j x) μ :=
  ((mom c).mul_const _).mono' (term_meas pm c j x).aestronglyMeasurable (ae_of_all _ (term_bound p pn c j x))

theorem term_deriv {d : ℕ} (p : ℝ → ℝ) (c : ℕ) (j : Fin d → ℕ) (x : Space d) (z : ℝ) :
    HasFDerivAt (fun y => term p c j y z) (∑ i,term p (c+1) (inc j i) x z • coeff i) x := by
  classical
  have coord (i : Fin d) : HasFDerivAt (fun y : Space d => jet (j i) (p z*y i)) ((p z*jet (j i+1) (p z*x i)) • coeff i) x := by
    have h := (jet_deriv (j i) (p z*x i)).comp_hasFDerivAt x ((coeff i).hasFDerivAt.const_smul (p z))
    rw [mul_comm (p z) _,mul_smul]
    exact h
  have h := (HasFDerivAt.finsetProd (u:=Finset.univ) (fun i _ => coord i)).const_smul ((p z)^c)
  apply h.congr_fderiv
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_smul,smul_eq_mul]
  congr 1
  unfold term
  rw [←Finset.mul_prod_erase Finset.univ (fun l => jet (inc j i l) (p z*x l)) (Finset.mem_univ i)]
  rw [show inc j i i=j i+1 by simp [inc]]
  have e : (∏ l ∈ Finset.univ.erase i, jet (inc j i l) (p z*x l))=∏ l ∈ Finset.univ.erase i, jet (j l) (p z*x l) :=
    Finset.prod_congr rfl fun l hl => by rw [show inc j i l=j l by exact Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _]
  rw [e,pow_succ]; ring

theorem smooth_expectation {d : ℕ} {p : ℝ → ℝ} {μ : Measure ℝ} (pm : Measurable p) (pn : ∀ z,0≤p z)
    (mom : ∀ n : ℕ,Integrable (fun z => (p z)^n) μ) (n c : ℕ) (j : Fin d → ℕ) :
    ContDiff ℝ n (fun x => ∫ z,term p c j x z ∂μ) := by
  induction n generalizing c j with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_of_dominated (fun x => (term_meas pm c j x).aestronglyMeasurable)
      (fun x => ae_of_all _ (term_bound p pn c j x)) ((mom c).mul_const _) (.of_forall (term_cont p c j))
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∑ i,(∫ z,term p (c+1) (inc j i) x z ∂μ) • coeff i,ContDiff.sum (fun i _ => (ih _ _).smul contDiff_const),?_⟩
    intro x
    let D := fun (x : Space d) (z : ℝ) => ∑ i, term p (c+1) (inc j i) x z • coeff i
    let boundD := fun z => ∑ i, cap p (c+1) (inc j i) z * ‖coeff i‖
    have di (x : Space d) (i : Fin d) := (term_int pm pn mom (c+1) (inc j i) x).smul_const (coeff i)
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=D) (s:=univ) (bound:=boundD) (x₀:=x) Filter.univ_mem
      (.of_forall fun x => (term_meas pm c j x).aestronglyMeasurable) (term_int pm pn mom c j x)
      ((integrable_finsetSum _ (fun i _ => di x i)).aestronglyMeasurable) ?_ ?_ (.of_forall fun z x _ => term_deriv p c j x z)
    · simpa [D,integral_finsetSum _ (fun i _ => di x i),integral_smul_const] using h
    · apply ae_of_all
      intro z y _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (term_bound p pn _ _ y z) (norm_nonneg _)
    · exact integrable_finsetSum _ fun i _ => ((mom (c+1)).mul_const _).mul_const _

end StableDensityJets
end

section
namespace StableRegionLaws
open MeasureTheory Set ProbabilityTheory Real StableRegionDepth
open scoped ContDiff ENNReal

def kernel (d : ℕ) (z : ℝ) (x : Space d) := ∏ i,scalarKernel (precision z) (x i)
def shared (d : ℕ) (x : Space d) := ∫ z,kernel d z x ∂halfNormal
def marginal (x : ℝ) := ∫ z,scalarKernel (precision z) x ∂halfNormal
def independent (d : ℕ) (x : Space d) := ∏ i,marginal (x i)

@[fun_prop] theorem scalar_meas {X : Type*} [MeasurableSpace X] {a x : X → ℝ} (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun y => scalarKernel (a y) (x y)) := ha.mul ((measurable_cauchyPDFReal 0 1).comp (ha.mul hx))

theorem kernel_meas (d : ℕ) : Measurable (Function.uncurry (kernel d)) := by
  change Measurable (fun v : ℝ × Space d => ∏ i,scalarKernel (precision v.1) (v.2 i))
  apply Finset.measurable_prod
  intro i _
  exact scalar_meas (precision_meas.comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

theorem kernel_pos (d : ℕ) (z : ℝ) (x : Space d) : 0<kernel d z x := Finset.prod_pos fun _ _ => scalar_pos (precision_pos _) _
theorem kernel_unit (d : ℕ) (z : ℝ) : ∫ x,kernel d z x=1 := by
  unfold kernel
  rw [integral_fin_nat_prod_volume_eq_prod (fun _ : Fin d => scalarKernel (precision z))]
  simp [scalar_unit (precision_pos z)]

theorem shared_unit (d : ℕ) : ∫ x,shared d x=1 := mixture_unit (kernel_meas d) (fun z x => (kernel_pos d z x).le) (kernel_unit d)
theorem marginal_unit : ∫ x,marginal x=1 := mixture_unit (scalar_meas (precision_meas.comp measurable_fst) measurable_snd)
  (fun z x => (scalar_pos (precision_pos z) x).le) (fun z => scalar_unit (precision_pos z))
theorem independent_unit (d : ℕ) : ∫ x,independent d x=1 := by
  unfold independent
  rw [integral_fin_nat_prod_volume_eq_prod (fun _ : Fin d => marginal)]; simp [marginal_unit]

theorem scalar_as_jet (a x : ℝ) : scalarKernel a x=(a/π)*StableDensityJets.jet 0 (a*x) := by
  simp [scalarKernel,cauchyPDFReal,StableDensityJets.jet_zero,div_eq_mul_inv,add_comm,mul_assoc]

theorem kernel_as_jet (d : ℕ) (x : Space d) (z : ℝ) :
    kernel d z x=(π⁻¹)^d*StableDensityJets.term precision d (fun _ => 0) x z := by
  simp [kernel,StableDensityJets.term,scalar_as_jet,Finset.prod_mul_distrib,div_eq_mul_inv,mul_pow,mul_assoc,mul_left_comm,mul_comm]

theorem kernel_int (d : ℕ) (x : Space d) : Integrable (fun z => kernel d z x) halfNormal := by
  simp_rw [kernel_as_jet]
  exact (StableDensityJets.term_int precision_meas (fun z => (precision_pos z).le) precision_moment_int _ _ _).const_mul _
theorem shared_pos (d : ℕ) (x : Space d) : 0<shared d x := by
  apply (integral_pos_iff_support_of_nonneg _ (kernel_int d x)).mpr
  · rw [show Function.support (fun z => kernel d z x)=univ by ext z; simp [Function.mem_support,(kernel_pos d z x).ne']]
    simp
  · exact fun z => (kernel_pos d z x).le

theorem shared_smooth (d : ℕ) : ContDiff ℝ ∞ (shared d) := by
  have eq : shared d = fun x => (π⁻¹)^d*∫ z,StableDensityJets.term precision d (fun _ => 0) x z ∂halfNormal :=
    funext fun x => by unfold shared; simp_rw [kernel_as_jet,integral_const_mul]
  rw [eq]
  exact contDiff_const.mul (contDiff_infty.mpr fun n => StableDensityJets.smooth_expectation precision_meas
    (fun z => (precision_pos z).le) precision_moment_int n d (fun _ => 0))

theorem marginal_eq (x : ℝ) : marginal x=shared 1 (fun _ => x) := by simp [shared,marginal,kernel]
theorem marginal_smooth : ContDiff ℝ ∞ marginal := by
  rw [show marginal=fun x => shared 1 (fun _ => x) from funext marginal_eq]
  exact (shared_smooth 1).comp (contDiff_pi.mpr fun _ => contDiff_id)
theorem marginal_pos (x : ℝ) : 0<marginal x := marginal_eq x ▸ shared_pos 1 _
theorem independent_smooth (d : ℕ) : ContDiff ℝ ∞ (independent d) :=
  contDiff_prod (fun i _ => marginal_smooth.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i))
theorem independent_pos (d : ℕ) (x : Space d) : 0 < independent d x := Finset.prod_pos fun i _ => marginal_pos (x i)

theorem shared_zero (d : ℕ) : shared d 0=(π⁻¹)^d*(2:ℝ)^d*((2*d-1).doubleFactorial : ℕ) := by
  unfold shared
  have e (z : ℝ) : kernel d z 0=(π⁻¹)^d*(precision z)^d := by
    simp [kernel,scalar_as_jet,StableDensityJets.jet_zero,div_eq_mul_inv,mul_pow,mul_comm]
  simp_rw [e,integral_const_mul,precision_moment]; ring
theorem independent_zero (d : ℕ) : independent d 0=(π⁻¹*2)^d := by
  have m : marginal 0=π⁻¹*2 := by rw [marginal_eq]; change shared 1 0=_; norm_num [shared_zero,Nat.doubleFactorial]
  simp [independent,m]

theorem scalar_char (t : ℝ) : (∫ x,phase (t*x)*(marginal x : ℂ))=(exp (-√|t|) : ℝ) := by
  unfold marginal
  rw [mixture_cf (K:=fun z x => scalarKernel (precision z) x) (scalar_meas (precision_meas.comp measurable_fst) measurable_snd)
    (fun z x => (scalar_pos (precision_pos z) x).le) (fun z => scalar_unit (precision_pos z)) _
    (by unfold phase; fun_prop) (fun x => phase_norm _)]
  simp_rw [scalar_cf (precision_pos _),neg_div,integral_complex_ofReal,levy_laplace (abs_nonneg t)]

theorem kernel_char {d : ℕ} (u : Space d) (z : ℝ) :
    (∫ x,phase (dot u x)*(kernel d z x : ℂ))=(exp (-(oneScale u/precision z)) : ℝ) := by
  simp only [dot,kernel,phase_sum,Complex.ofReal_prod,←Finset.prod_mul_distrib]
  rw [integral_fin_nat_prod_volume_eq_prod (fun i : Fin d => fun x : ℝ => phase (u i*x)*(scalarKernel (precision z) x : ℂ))]
  simp_rw [scalar_cf (precision_pos _)]
  norm_cast
  rw [←Real.exp_sum]; congr 1
  simp [oneScale,neg_div,←Finset.sum_div,Finset.sum_neg_distrib]

theorem shared_char {d : ℕ} (u : Space d) : (∫ x,phase (dot u x)*(shared d x : ℂ))=(exp (-√(oneScale u)) : ℝ) := by
  unfold shared
  rw [mixture_cf (kernel_meas d) (fun z x => (kernel_pos d z x).le) (kernel_unit d) _ (by unfold phase dot; fun_prop) (fun _ => phase_norm _)]
  simp_rw [kernel_char]
  rw [integral_complex_ofReal,levy_laplace (show 0≤oneScale u from Finset.sum_nonneg (fun i _ => abs_nonneg (u i)))]

theorem independent_char {d : ℕ} (u : Space d) :
    (∫ x,phase (dot u x)*(independent d x : ℂ))=(exp (-(∑ i,√|u i|)) : ℝ) := by
  simp only [dot,independent,phase_sum,Complex.ofReal_prod,←Finset.prod_mul_distrib]
  rw [integral_fin_nat_prod_volume_eq_prod (fun i : Fin d => fun x : ℝ => phase (u i*x)*(marginal x : ℂ))]
  simp_rw [scalar_char]
  norm_cast
  rw [←Real.exp_sum,Finset.sum_neg_distrib]

theorem marginal_even (x : ℝ) : marginal (-x)=marginal x := by
  unfold marginal; apply integral_congr_ae; filter_upwards with z
  simp [scalarKernel,cauchyPDFReal]

end StableRegionLaws
end

section
namespace StableRegionLaws
open Set MeasureTheory ProbabilityTheory Real StableRegionDepth
open scoped Topology
def P (d : ℕ) := densityLaw volume (shared d)
def Q (d : ℕ) := densityLaw volume (independent d)
def M := densityLaw volume marginal
instance (d : ℕ) : IsProbabilityMeasure (P d) := density_prob (fun x => (shared_pos d x).le) (shared_unit d)
instance (d : ℕ) : IsProbabilityMeasure (Q d) := density_prob (fun x => (independent_pos d x).le) (independent_unit d)
instance : IsProbabilityMeasure M := density_prob (fun x => (marginal_pos x).le) marginal_unit

def F (x : ℝ) := M.real (Iic x)
theorem marginal_int : Integrable marginal := Integrable.of_integral_ne_zero (by rw [marginal_unit]; norm_num)
theorem cumulative_eq (x : ℝ) : F x=∫ y in Iic x,marginal y :=
  density_mass marginal_int (fun y => (marginal_pos y).le) measurableSet_Iic
theorem cumulative_half : F 0=1/2 := by
  have e : (∫ x in Iic 0,marginal x)=∫ x in Ioi 0,marginal x := by
    simpa [marginal_even] using (integral_comp_neg_Ioi 0 marginal).symm
  have h := integral_add_compl (s:=Ioi 0) measurableSet_Ioi marginal_int
  rw [compl_Ioi,marginal_unit] at h
  rw [cumulative_eq]; linarith
theorem cumulative_deriv (x : ℝ) : HasDerivAt F (marginal x) x := by
  have b := intervalIntegral.integral_hasDerivAt_right (marginal_smooth.continuous.intervalIntegrable 0 x)
    marginal_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter marginal_smooth.continuous.continuousAt
  have eq : F=fun y => F 0+∫ t in 0..y,marginal t := by
    funext y; rw [cumulative_eq,cumulative_eq,←intervalIntegral.integral_Iic_sub_Iic marginal_int.integrableOn marginal_int.integrableOn]; ring
  rw [eq]; exact b.const_add _
theorem cumulative_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (cumulative_deriv x).continuousAt
theorem cumulative_strict : StrictMono F := strictMono_of_deriv_pos fun x => (cumulative_deriv x).deriv.symm ▸ marginal_pos x

theorem dot_cont {d : ℕ} (u : Space d) : Continuous (dot u) := by unfold dot; fun_prop
theorem dot_scale {d : ℕ} (u x : Space d) (a : ℝ) : dot (a • u) x=a*dot u x := by
  simp [dot,Finset.mul_sum,mul_assoc]
theorem one_scale {d : ℕ} (u : Space d) (t : ℝ) : oneScale (t • u) = |t| *oneScale u := by simp [oneScale,abs_mul,Finset.mul_sum]
theorem root_scale {d : ℕ} (u : Space d) (t : ℝ) : (∑ i,√|(t • u) i|)=√|t| *(∑ i,√|u i|) := by
  simp [abs_mul,sqrt_mul (abs_nonneg t),Finset.mul_sum]

theorem marginal_char (t : ℝ) : (∫ x,phase (t*x) ∂M)=(exp (-√|t|) : ℝ) := by
  rw [M,density_test marginal_smooth.continuous.measurable (fun x => (marginal_pos x).le)]
  exact scalar_char t

theorem scale_char (a t : ℝ) : charFun (M.map (fun x => a*x)) t=(exp (-√|t*a|) : ℝ) := by
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop)]
  convert marginal_char (t*a) using 1
  congr 1; funext x
  unfold phase; congr 1; push_cast; ring

theorem projection_char {d : ℕ} (μ : Measure (Space d)) (u : Space d) (t : ℝ) :
    charFun (μ.map (dot u)) t=∫ x,phase (dot (t • u) x) ∂μ := by
  rw [charFun_apply_real,integral_map (dot_cont u).measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae; filter_upwards with x
  simp [phase,dot_scale,mul_comm]

theorem shared_projection {d : ℕ} (u : Space d) : (P d).map (dot u)=M.map (fun x => (oneScale u)*x) := by
  apply Measure.ext_of_charFun
  funext t
  rw [projection_char,scale_char,P,density_test (shared_smooth d).continuous.measurable (fun x => (shared_pos d x).le),
    shared_char,one_scale,abs_mul t (oneScale u),abs_of_nonneg (show 0≤oneScale u from Finset.sum_nonneg (fun i _ => abs_nonneg _))]

theorem independent_projection {d : ℕ} (u : Space d) : (Q d).map (dot u)=M.map (fun x => (halfScale u)*x) := by
  apply Measure.ext_of_charFun
  funext t
  rw [projection_char,scale_char,Q,density_test (independent_smooth d).continuous.measurable (fun x => (independent_pos d x).le),
    independent_char,root_scale,abs_mul t (halfScale u),abs_of_nonneg (show 0≤halfScale u from sq_nonneg _),sqrt_mul (abs_nonneg t),halfScale,
    sqrt_sq (Finset.sum_nonneg fun i _ => sqrt_nonneg _)]

theorem projection_cut {d : ℕ} (μ : Measure (Space d)) (u x : Space d) {a : ℝ} (ha : 0<a)
    (h : μ.map (dot u)=M.map (fun t => a*t)) : μ.real (cut u x)=F (dot u x/a) := by
  have eq := congrArg (fun N : Measure ℝ => N.real (Iic (dot u x))) h
  simp only [measureReal_def,Measure.map_apply (dot_cont u).measurable measurableSet_Iic,
    Measure.map_apply (show Measurable (fun t : ℝ => a*t) by fun_prop) measurableSet_Iic] at eq
  change (μ ((dot u) ⁻¹' Iic (dot u x))).toReal=(M (Iic (dot u x/a))).toReal
  rw [eq]
  congr 2; ext t; simp [le_div_iff₀ ha,mul_comm]

theorem shared_cut {d : ℕ} {u : Space d} (nz : u≠0) (x : Space d) : (P d).real (cut u x)=F (dot u x/oneScale u) :=
  projection_cut _ _ _ (scale_pos nz) (shared_projection u)
theorem independent_cut {d : ℕ} {u : Space d} (nz : u≠0) (x : Space d) : (Q d).real (cut u x)=F (dot u x/halfScale u) :=
  projection_cut _ _ _ ((scale_pos nz).trans_le (scale_le u)) (independent_projection u)

end StableRegionLaws
end

section
namespace StableRegionDepth
open Set Metric MeasureTheory Filter
open scoped Topology
def cube (d : ℕ) (r : ℝ) : Set (Space d) := closedBall 0 r

theorem cube_volume_pos (d : ℕ) {r : ℝ} (hr : 0<r) : 0<volume.real (cube d r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne

theorem cube_average {d : ℕ} {f : Space d → ℝ} (fc : ContinuousAt f 0) (fi : Integrable f) :
    Tendsto (fun r => (∫ x in cube d r,f x)/volume.real (cube d r)) (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε ep
  obtain ⟨δ,dp,distbound⟩ := (Metric.continuousAt_iff.mp fc) (ε/2) (half_pos ep)
  refine ⟨δ,dp,fun r hr rd => ?_⟩
  have rp : 0<r := hr
  rw [Real.dist_eq,sub_zero,abs_of_pos rp] at rd
  have bp := cube_volume_pos d rp
  have bound (x : Space d) (hx : x∈cube d r) : |f x-f 0|<ε/2 :=
    distbound (show dist x 0<δ from (mem_closedBall.mp hx).trans_lt rd)
  have lower : (f 0-ε/2)*volume.real (cube d r) ≤ ∫ x in cube d r,f x := by
    rw [mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) fi.integrableOn measurableSet_closedBall
      (fun x hx => by linarith [(abs_lt.mp (bound x hx)).1])
  have upper : (∫ x in cube d r,f x) ≤ (f 0+ε/2)*volume.real (cube d r) := by
    rw [mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on fi.integrableOn (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
      (fun x hx => by linarith [(abs_lt.mp (bound x hx)).2])
  rw [Real.dist_eq,abs_lt]
  have lelow := (le_div_iff₀ bp).mpr lower
  have leup := (div_le_iff₀ bp).mpr upper
  constructor <;> linarith

theorem cube_ratio {d : ℕ} {f g : Space d → ℝ} (fc : ContinuousAt f 0) (gc : ContinuousAt g 0)
    (fi : Integrable f) (gi : Integrable g) (nz : g 0≠0) :
    Tendsto (fun r => (∫ x in cube d r,f x)/(∫ x in cube d r,g x)) (𝓝[>] 0) (𝓝 (f 0/g 0)) := by
  apply ((cube_average fc fi).div (cube_average gc gi) nz).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_div_div_cancel_right₀ (cube_volume_pos d hr).ne' _ _

def radius (F : ℝ → ℝ) (α : ℝ) := -(Function.invFun F α)
theorem radius_values {F : ℝ → ℝ} (fc : Continuous F) (inc : StrictMono F) (z : F 0=1/2) :
    ∀ᶠ α in 𝓝[<] (1/2 : ℝ), 0<radius F α ∧ F (-(radius F α))=α := by
  have lo : F (-1)<1/2 := z ▸ inc (by norm_num : (-1:ℝ)<0)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds lo),self_mem_nhdsWithin] with α ha hb
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (a:= -1) (b:=0) (by norm_num) fc.continuousOn (show α∈Icc (F (-1)) (F 0) from ⟨ha.le,z ▸ le_of_lt hb⟩)
  have yy := Function.leftInverse_invFun inc.injective y
  rw [ey] at yy
  have yl : y<0 := inc.lt_iff_lt.mp (by simpa [ey,z] using hb)
  simpa [radius,yy,ey] using yl

theorem radius_tendsto {F : ℝ → ℝ} (fc : Continuous F) (inc : StrictMono F) (z : F 0=1/2) :
    Tendsto (radius F) (𝓝[<] (1/2:ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,(radius_values fc inc z).mono fun _ h => h.1⟩
  rw [Metric.tendsto_nhds]
  intro ε ep
  have lo : F (-ε)<1/2 := z ▸ inc (neg_neg_of_pos ep)
  filter_upwards [radius_values fc inc z,eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds lo)] with α h gt
  rw [Real.dist_eq,sub_zero,abs_of_pos h.1]
  have less := inc.lt_iff_lt.mp (gt.trans_eq h.2.symm); linarith

theorem regions_limit {d : ℕ} (P Q : Measure (Space d)) {F : ℝ → ℝ} (fc : Continuous F) (inc : StrictMono F) (z : F 0=1/2)
    (dp : ∀ x,depth P x=F (-‖x‖)) {R : ℝ} (lim : Tendsto (fun r => P.real (cube d r)/Q.real (cube d r)) (𝓝[>] 0) (𝓝 R)) :
    Tendsto (fun α => P.real {x | α≤depth P x}/Q.real {x | α≤depth P x}) (𝓝[<] (1/2:ℝ)) (𝓝 R) := by
  apply (lim.comp (radius_tendsto fc inc z)).congr'
  filter_upwards [radius_values fc inc z] with α h
  change P.real (cube d (radius F α))/Q.real (cube d (radius F α))=_
  have e := depth_region_cube P inc dp (radius F α)
  rw [h.2] at e
  change _=P.real {x | α≤depth P x}/Q.real {x | α≤depth P x}
  rw [e]; rfl

end StableRegionDepth
end

section
namespace StableRegionLaws
open MeasureTheory Set Filter Real StableRegionDepth
open scoped Topology ENNReal NNReal ContDiff
def region {d : ℕ} (μ : Measure (Space d)) (α : ℝ) := {x | α≤depth μ x}

theorem all_mixture_depths {d : ℕ} (hd : 0<d) (a b : ℝ≥0) (h : a+b=1) (x : Space d) :
    depth (mix a b (P d) (Q d)) x=F (-‖x‖) := depth_from_projections hd _ _ _ cumulative_strict.monotone
      (fun _ nz x => shared_cut nz x) (fun _ nz x => independent_cut nz x) a b h x
theorem P_depth {d : ℕ} (hd : 0<d) (x : Space d) : depth (P d) x=F (-‖x‖) := by
  simpa [mix] using all_mixture_depths hd 1 0 (by norm_num) x
theorem Q_depth {d : ℕ} (hd : 0<d) (x : Space d) : depth (Q d) x=F (-‖x‖) := by
  simpa [mix] using all_mixture_depths hd 0 1 (by norm_num) x

theorem mixture_probability (d : ℕ) (a b : ℝ≥0) (h : a+b=1) : IsProbabilityMeasure (mix a b (P d) (Q d)) := by
  constructor
  simp [mix,Measure.smul_apply,NNReal.smul_def,←ENNReal.coe_add,h]

theorem witness_ratio {d : ℕ} (hd : 0<d) : Tendsto (fun α => (P d).real (region (P d) α)/(Q d).real (region (P d) α))
    (𝓝[<] (1/2:ℝ)) (𝓝 (((2*d-1).doubleFactorial : ℕ) : ℝ)) := by
  apply regions_limit _ _ cumulative_cont cumulative_strict cumulative_half (P_depth hd)
  have fi : Integrable (shared d) := Integrable.of_integral_ne_zero (by rw [shared_unit]; norm_num)
  have gi : Integrable (independent d) := Integrable.of_integral_ne_zero (by rw [independent_unit]; norm_num)
  have cubeLim := cube_ratio (shared_smooth d).continuous.continuousAt (independent_smooth d).continuous.continuousAt
    fi gi (independent_pos d 0).ne'
  have e : shared d 0/independent d 0=((2*d-1).doubleFactorial : ℕ) := by
    rw [shared_zero,independent_zero,mul_pow]; field_simp
  rw [e] at cubeLim
  apply cubeLim.congr'
  refine .of_forall fun r => ?_
  change (∫ x in cube d r,shared d x)/(∫ x in cube d r,independent d x) = (P d).real (cube d r)/(Q d).real (cube d r)
  have ms : MeasurableSet (cube d r) := measurableSet_closedBall
  rw [P,Q,density_mass fi (fun x => (shared_pos d x).le) ms,density_mass gi (fun x => (independent_pos d x).le) ms]

theorem odd_factor_grows {d : ℕ} (hd : 2≤d) : 1<(2*d-1).doubleFactorial := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2*(2+n)-1=(2*n+1)+2 by omega,Nat.doubleFactorial_add_two]
  have pos := Nat.doubleFactorial_pos (2*n+1)
  nlinarith

/-- In every dimension at least two, actual Borel laws with positive smooth densities
have all the same depth values and a limiting ratio of common central-region contents
equal to the odd double factorial. Every mixture has the same depth, with masses
interpolating throughout a nondegenerate interval for all sufficiently central levels. -/
theorem probability_content_nonuniqueness (d : ℕ) (hd : 2≤d) :
    ∃ f g : Space d → ℝ, (ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g) ∧ (∀ x,0<f x ∧ 0<g x) ∧
      let μ := densityLaw volume f; let ν := densityLaw volume g
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x,depth μ x=depth ν x) ∧
      (∀ a b : ℝ≥0, a+b=1 → IsProbabilityMeasure (mix a b μ ν) ∧ (∀ x,depth (mix a b μ ν) x=depth μ x) ∧
        ∀ α,(mix a b μ ν).real (region μ α)=a*μ.real (region μ α)+b*ν.real (region μ α)) ∧
      Tendsto (fun α => μ.real (region μ α)/ν.real (region μ α)) (𝓝[<] (1/2 : ℝ)) (𝓝 (((2*d-1).doubleFactorial : ℕ) : ℝ)) ∧
      ∀ᶠ α in 𝓝[<] (1/2 : ℝ),ν.real (region μ α)<μ.real (region μ α) := by
  have dp : 0<d := by omega
  refine ⟨shared d,independent d,⟨shared_smooth d,independent_smooth d⟩,fun x => ⟨shared_pos d x,independent_pos d x⟩,?_⟩
  change IsProbabilityMeasure (P d) ∧ IsProbabilityMeasure (Q d) ∧ _
  refine ⟨inferInstance,inferInstance,fun x => (P_depth dp x).trans (Q_depth dp x).symm,fun a b h =>
    ⟨mixture_probability d a b h,fun x => (all_mixture_depths dp a b h x).trans (P_depth dp x).symm,
      fun α => mix_mass a b (P d) (Q d) _⟩,witness_ratio dp,?_⟩
  have fgt : (1:ℝ)<((2*d-1).doubleFactorial : ℕ) := by exact_mod_cast odd_factor_grows hd
  filter_upwards [(witness_ratio dp).eventually (lt_mem_nhds fgt)] with α h
  change 1<(P d).real (region (P d) α)/(Q d).real (region (P d) α) at h
  change (Q d).real (region (P d) α)<(P d).real (region (P d) α)
  have pos : 0 < (Q d).real (region (P d) α) := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
    intro e
    rw [←e,div_zero] at h; linarith
  exact by simpa using (lt_div_iff₀ pos).mp h

end StableRegionLaws
end
