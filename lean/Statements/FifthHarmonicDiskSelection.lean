module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Analytic.CPolynomialDef
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section

section
namespace FifthDisk
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

def angleWeight (a t : ℝ) := (1+a*cos (5*t))/(2*π)
def arc := Ioo (-π) π
def angles (a : ℝ) : Measure ℝ := (volume.restrict arc).withDensity (fun t => ENNReal.ofReal (angleWeight a t))

theorem weight_nonneg {a : ℝ} (ha : |a|≤1) (t : ℝ) : 0≤angleWeight a t := by
  apply div_nonneg _ (by positivity)
  have := (neg_abs_le (a*cos (5*t))).trans' (neg_le_neg (show |a*cos (5*t)|≤1 by
    rw [abs_mul]; exact (mul_le_mul ha (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
  linarith

theorem weight_cont (a : ℝ) : Continuous (angleWeight a) := by unfold angleWeight;fun_prop

theorem restrictedArc : volume.restrict arc=volume.restrict (Ioc (-π) π) := Measure.restrict_congr_set Ioo_ae_eq_Ioc

theorem angle_integral {a : ℝ} (ha : |a|≤1) (F : ℝ→ℝ) :
    (∫ t,F t ∂angles a) = ∫ t in -π..π,angleWeight a t*F t := by
  unfold angles
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop [angleWeight]) (by simp),
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),←restrictedArc]
  simp [ENNReal.toReal_ofReal (weight_nonneg ha _),smul_eq_mul,weight_nonneg ha]

theorem sin5angle (t : ℝ) : HasDerivAt (fun t => sin (5*t)/5) (cos (5*t)) t := by
  convert (((hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul 5)).div_const 5) using 1 <;> simp <;> ring

theorem int_weight (a u v : ℝ) : (∫ t in u..v,angleWeight a t)=
    ((v-u)+a/5*(sin (5*v)-sin (5*u)))/(2*π) := by
  let f (t : ℝ) := (t+a*(sin (5*t)/5))/(2*π)
  have der (t : ℝ) : HasDerivAt f (angleWeight a t) t := by
    simpa [f,angleWeight] using ((hasDerivAt_id t).add ((sin5angle t).const_mul a)).div_const (2*π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) ((weight_cont a).intervalIntegrable ..)]
  dsimp [f];ring

theorem sin5pi : sin (5*π)=0 := by simpa using sin_nat_mul_pi 5

theorem int_whole (a : ℝ) : (∫ t in -π..π,angleWeight a t)=1 := by
  rw [int_weight, mul_neg, sin_neg,sin5pi]; field_simp; ring

theorem prob_angles {a : ℝ} (ha : |a|≤1) : IsProbabilityMeasure (angles a) := by
  have i : Integrable (angleWeight a) (volume.restrict arc) := by
    rw [restrictedArc]; exact ((weight_cont a).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  constructor
  rw [angles,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (weight_nonneg ha)),restrictedArc,
    ←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),int_whole,ENNReal.ofReal_one]

theorem weight_period (a : ℝ) : Function.Periodic (angleWeight a) (2*π) := by
  intro t
  unfold angleWeight
  have e : 5*(t+2*π) = 5*t+5*(2*π) := by ring
  rw [e, show (5:ℝ)*(2*π) = (5:ℕ) • (2*π) by simp,cos_periodic.nsmul 5]

theorem obtuse_int (a s : ℝ) : (∫ t in -π..π, if cos (t-s)≤0 then angleWeight a t else 0) =
    (π-2*a/5*cos (5*s))/(2*π) := by
  let f := fun t => if cos (t-s)≤0 then angleWeight a t else 0
  have per : Function.Periodic f (2*π) := by
    intro t; simp only [f,show t+2*π-s=t-s+2*π by ring,cos_periodic _,weight_period a t]
  let u:=s+π/2
  let v:=s+3*π/2
  let w:=s+5*π/2
  have uv : u≤v := by dsimp [u,v];linarith [pi_pos]
  have vw : v≤w := by dsimp [w,v];linarith [pi_pos]
  have split : IntervalIntegrable f volume u v ∧ IntervalIntegrable f volume v w := by
    have h (q r : ℝ) : IntervalIntegrable f volume q r := by
      have : f=({t : ℝ | cos (t-s)≤0}).indicator (angleWeight a) := by funext t; rfl
      rw [this,intervalIntegrable_iff]; apply ((weight_cont a).intervalIntegrable q r (μ:=volume)).def'.indicator
      exact measurableSet_le (by fun_prop) measurable_const
    exact ⟨h u v,h v w⟩
  have first : (∫ t in u..v,f t)=∫ t in u..v,angleWeight a t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le uv] at ht
    simp [f,cos_nonpos_of_pi_div_two_le_of_le (by dsimp [u] at ht;linarith [ht.1] : π/2≤t-s)
        (by dsimp [v] at ht;linarith [ht.2] : t-s≤π+π/2)]
  have second : (∫ t in v..w,f t)=0 := by
    rw [intervalIntegral.integral_of_le vw,←setIntegral_congr_set (Ioo_ae_eq_Ioc (μ:=volume))]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have h : 0<cos (t-s) := by
      rw [←cos_periodic.sub_eq (t-s)]
      apply cos_pos_of_mem_Ioo; constructor <;> dsimp [w,v] at ht <;> linarith [ht.1,ht.2]
    simp [f,not_le.mpr h]
  change (∫ t in -π..π,f t)=_
  have shift := per.intervalIntegral_add_eq (-π) u
  rw [show -π+2*π=π by ring,show u+2*π=w by dsimp [u,w];ring] at shift
  rw [shift,
    ←intervalIntegral.integral_add_adjacent_intervals split.1 split.2,first,second,add_zero,int_weight]
  have l : sin (5*u)=cos (5*s) := by
    rw [show 5*u=(5*s+π/2)+2*π by dsimp [u];ring,sin_periodic,sin_add_pi_div_two]
  have r : sin (5*v)= -cos (5*s) := by
    rw [show 5*v=(5*s-π/2)+(4:ℕ) • (2*π) by dsimp [v];simp;ring,sin_periodic.nsmul 4,sin_sub]; simp
  rw [r,l]; dsimp [v,u];ring

def obtuseAngles := {p : ℝ×ℝ | cos (p.2-p.1)≤0}

theorem obtuse_meas : MeasurableSet obtuseAngles := measurableSet_le (by fun_prop) measurable_const

theorem obtuse_slice {a : ℝ} (ha : |a|≤1) (s : ℝ) :
    (∫ t, obtuseAngles.indicator (1 : ℝ×ℝ→ℝ) (s,t) ∂angles a) =
    (π-2*a/5*cos (5*s))/(2*π) := by
  rw [angle_integral ha]
  refine Eq.trans ?_ (obtuse_int a s)
  apply intervalIntegral.integral_congr;intro t _
  by_cases h : cos (t-s)≤0 <;> simp [obtuseAngles,Set.indicator,h]

theorem int_cos5 : (∫ t in -π..π,cos (5*t))=0 := by
  rw [intervalIntegral.integral_comp_mul_left cos (by norm_num : (5:ℝ)≠0),integral_cos,mul_neg,sin_neg,sin5pi];simp

theorem int_cos5_sq : (∫ t in -π..π,cos (5*t)^2)=π := by
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => cos t^2) (by norm_num : (5:ℝ)≠0),integral_cos_sq,mul_neg,sin_neg,sin5pi];simp

theorem cos5_mean {a : ℝ} (ha : |a|≤1) : (∫ t,cos (5*t) ∂angles a)=a/2 := by
  rw [angle_integral ha]
  have eq (t : ℝ) : angleWeight a t*cos (5*t)=(1/(2*π))*(cos (5*t)+a*cos (5*t)^2) := by unfold angleWeight;ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,int_cos5,int_cos5_sq]
  field_simp;ring

theorem angular_coverage {a : ℝ} (ha : |a|≤1) :
    ((angles a).prod (angles a)).real obtuseAngles=1/2-a^2/(10*π) := by
  letI := prob_angles ha
  rw [←integral_indicator_one obtuse_meas,integral_prod (obtuseAngles.indicator (1 : ℝ×ℝ→ℝ)) (show Integrable _ ((angles a).prod (angles a)) from (integrable_const (1:ℝ)).indicator obtuse_meas)]
  simp_rw [obtuse_slice ha]
  have int : Integrable (fun t => cos (5*t)) (angles a) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using abs_cos_le_one (5*t))
  rw [integral_div,integral_sub (integrable_const _) (int.const_mul _),integral_const,integral_const_mul,cos5_mean ha]
  simp;field_simp;ring

end FifthDisk
end

section
namespace FifthDisk
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

def eps : ℝ := 1/1000
def mono (j : ℕ) (b r : ℝ) := r^j*exp (-b*r^2)
def moment (j : ℕ) (b : ℝ) := ∫ r in Ioi (0:ℝ),mono j b r
def amplitude := eps*moment 6 (3/((2:ℕ):ℝ))
def h (z : ℂ) := (z^5).re * exp (-Complex.normSq z)
def gaussian (z : ℂ) := exp (-Complex.normSq z/((2:ℕ):ℝ))/(((2:ℕ):ℝ)*π)
def density (z : ℂ) := gaussian z*(1+eps*h z)
def law := volume.withDensity (fun z : ℂ => ENNReal.ofReal (density z))

theorem moment_int (j : ℕ) {b : ℝ} (hb : 0<b) : IntegrableOn (mono j b) (Ioi 0) := by
  unfold mono
  simpa [Real.rpow_natCast,Real.rpow_two,neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(j:ℝ)) (p:=2) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by norm_num) hb

theorem moment_eval (j : ℕ) {b : ℝ} (hb : 0<b) :
    moment j b=b^(-((j:ℝ)+1)/2)*(1/2)*Gamma (((j:ℝ)+1)/2) := by
  simpa [moment,mono,Real.rpow_natCast,Real.rpow_two] using
    (integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(j:ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hb)

theorem first_moment : moment 1 (1/2)=1 := by
  rw [moment_eval 1 (by norm_num : (0:ℝ)<1/2)]
  norm_num [Real.rpow_neg_one,Real.Gamma_one]
theorem moment6_sq : (moment 6 (3/2))^2=25*π/486 := by
  rw [moment_eval 6 (by norm_num : (0:ℝ)<3/2)]
  have g : Gamma (7/2) = 15/8 * √π := by
    have h1 := Gamma_add_one (by norm_num : (1/2:ℝ)≠0)
    have h2 := Gamma_add_one (by norm_num : (3/2:ℝ)≠0)
    have h3 := Gamma_add_one (by norm_num : (5/2:ℝ)≠0)
    rw [Gamma_one_half_eq] at h1
    norm_num at h1 h2 h3
    linear_combination h3 + 5/2*h2 + 15/4*h1
  have pow : ((3/2:ℝ) ^ (-(7/2):ℝ))^2 = (2/3:ℝ)^7 := by
    rw [←rpow_natCast _ 2,←rpow_mul (by norm_num)];norm_num [Real.rpow_intCast]
  norm_num only [Nat.cast_ofNat] at *
  rw [g,mul_pow,mul_pow,pow,mul_pow,sq_sqrt pi_pos.le]
  ring
theorem amp_le : |amplitude|≤1 := by
  have sq : amplitude^2=π/19440000 := by unfold amplitude eps; norm_num only [Nat.cast_ofNat];rw [mul_pow,moment6_sq];ring
  rw [abs_le]; constructor <;> nlinarith [pi_lt_four,sq_nonneg (amplitude-1),sq_nonneg (amplitude+1)]
theorem exact_fraction : 1/2-amplitude^2/(10*π)=(97199999:ℝ)/194400000 := by
  unfold amplitude eps;norm_num only [Nat.cast_ofNat];rw [mul_pow,moment6_sq];field_simp;ring

theorem power_exp_bound {r : ℝ} (hr : 0≤r) : r^5*exp (-r^2) ≤ 6 := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  by_cases low : r≤1
  · have a : r^5≤1 := pow_le_one₀ hr low
    linarith [one_le_exp (sq_nonneg r)]
  · have b := Real.pow_div_factorial_le_exp (r^2) (sq_nonneg r) 3
    norm_num at b
    have : r^5 ≤ r^5*r := le_mul_of_one_le_right (pow_nonneg hr _) (le_of_not_ge low)
    nlinarith
theorem abs_h (z : ℂ) : |h z| ≤ 6 := by
  rw [h,abs_mul,abs_of_pos (exp_pos _),Complex.normSq_eq_norm_sq]
  apply le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (exp_pos _).le)
  rw [norm_pow]; exact power_exp_bound (norm_nonneg _)
theorem density_pos (z : ℂ) : 0<density z := by
  unfold density gaussian
  apply mul_pos (div_pos (exp_pos _) (by positivity))
  have hr := (abs_le.mp (abs_h z)).1
  unfold eps;linarith
theorem density_analytic (z : ℂ) : AnalyticAt ℝ density z := by
  have normS : AnalyticAt ℝ (fun z : ℂ => Complex.normSq z) z := by
    simp only [Complex.normSq_apply]
    change AnalyticAt ℝ (fun t : ℂ => t.re*t.re+t.im*t.im) _
    exact ((Complex.reCLM.analyticAt _).mul (Complex.reCLM.analyticAt _)).add ((Complex.imCLM.analyticAt _).mul (Complex.imCLM.analyticAt _))
  have power : AnalyticAt ℝ (fun t : ℂ => (t^5).re) z :=
    (Complex.reCLM.analyticAt _).comp ((analyticAt_id (𝕜:=ℝ) (z:=z)).pow 5)
  unfold density gaussian h
  fun_prop (disch := positivity)
theorem density_meas : Measurable density := (continuous_iff_continuousAt.mpr (fun z => (density_analytic z).continuousAt)).measurable

theorem polar_fifth {r t : ℝ} : ((Complex.polarCoord.symm (r,t))^5).re = r^5*cos (5*t) := by
  rw [Complex.polarCoord_symm_apply,mul_pow]
  simp only [←Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin]
  rw [Complex.cos_add_sin_mul_I_pow]
  norm_num only [Nat.cast_ofNat]
  rw [show (5:ℂ)*(t:ℂ)=(↑(5*t):ℂ) by push_cast;ring]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,sub_zero,add_zero]
theorem polar_weight {r t : ℝ} (hr : 0≤r) :
    r*density (Complex.polarCoord.symm (r,t)) =
    (mono 1 (1/2) r + (eps*cos (5*t))*mono 6 (3/2) r)/(2*π) := by
  unfold density gaussian h
  rw [Complex.normSq_eq_norm_sq,Complex.norm_polarCoord_symm,abs_of_nonneg hr,polar_fifth]
  have expmul : exp (-r^2/2)*exp (-r^2) = exp (-(3/2)*r^2) := by rw [←exp_add];congr 1;ring
  unfold mono; rw [show -(1/2)*r^2= -r^2/2 by ring,←expmul];ring

theorem radial_weight_int (t : ℝ) : IntegrableOn (fun r : ℝ => r*density (Complex.polarCoord.symm (r,t))) (Ioi 0) := by
  apply IntegrableOn.congr_fun (((moment_int 1 (by norm_num : (0:ℝ)<1/2)).add ((moment_int 6 (by norm_num : (0:ℝ)<3/2)).const_mul (eps*cos (5*t)))).div_const (2*π)) _ measurableSet_Ioi
  intro r hr;exact (polar_weight hr.le).symm

theorem radial_slice (t : ℝ) : (∫ r in Ioi (0:ℝ),r*density (Complex.polarCoord.symm (r,t))) =
    (1+amplitude*cos (5*t))/(2*π) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => polar_weight (t:=t) hr.le),integral_div,
    integral_add (moment_int 1 (by norm_num)) ((moment_int 6 (by norm_num)).const_mul (eps*cos (5*t))),integral_const_mul]
  change (moment 1 _ + _ * moment 6 _)/(2*π)=_
  rw [first_moment]; unfold amplitude;ring
end FifthDisk
end

section
namespace FifthDisk
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

theorem angular_marginal : law.map Complex.arg=angles amplitude := by
  have polarMeas : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply];fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Complex.measurable_arg,law,
    lintegral_withDensity_eq_lintegral_mul volume (density_meas.ennreal_ofReal) ((show Measurable (fun z : ℂ => f z.arg) from hf.comp Complex.measurable_arg)),
    ←Complex.lintegral_comp_polarCoord_symm]
  unfold angles
  rw [lintegral_withDensity_eq_lintegral_mul _ (weight_cont _).measurable.ennreal_ofReal hf]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ arc, ENNReal.ofReal p.1 *
    (ENNReal.ofReal (density (Complex.polarCoord.symm p))*f (Complex.arg (Complex.polarCoord.symm p))))=_
  rw [Measure.volume_eq_prod ℝ ℝ,setLIntegral_prod_symm _ (by
    apply Measurable.aemeasurable
    apply Measurable.mul (by fun_prop)
    exact ((density_meas.ennreal_ofReal).mul (hf.comp Complex.measurable_arg)).comp polarMeas)]
  apply setLIntegral_congr_fun (show MeasurableSet arc from measurableSet_Ioo)
  intro θ hθ
  dsimp only
  have point {r : ℝ} (hr : 0<r) : Complex.arg (Complex.polarCoord.symm (r,θ))=θ := by
    rw [Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin]; exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1,hθ.2.le⟩
  rw [setLIntegral_congr_fun measurableSet_Ioi (g:=fun r => ENNReal.ofReal (r*density (Complex.polarCoord.symm (r,θ))) * f θ)
    (fun r hr => by dsimp only;rw [point hr,ENNReal.ofReal_mul hr.le,mul_assoc]),
    lintegral_mul_const _ (by exact ((measurable_id.mul (density_meas.comp (polarMeas.comp (measurable_id.prodMk measurable_const)))).ennreal_ofReal)),
    ←ofReal_integral_eq_lintegral_ofReal (radial_weight_int θ) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      exact mul_nonneg hr.le (density_pos _).le),radial_slice]
  rfl

instance : IsProbabilityMeasure law := by
  have := prob_angles amp_le
  apply (Measure.isProbabilityMeasure_map_iff Complex.measurable_arg.aemeasurable).mp
  rwa [angular_marginal]
instance : NullSingletonClass law := by unfold law;infer_instance

def diskSet (x : ℂ) := {p : ℂ × ℂ | (p.1.re-x.re)*(p.2.re-x.re)+(p.1.im-x.im)*(p.2.im-x.im)≤0}
def depth (μ : Measure ℂ) (x : ℂ) := (μ.prod μ).real (diskSet x)
theorem disk_meas (x : ℂ) : MeasurableSet (diskSet x) := by unfold diskSet;exact measurableSet_le (by fun_prop) measurable_const

theorem dot_angle (z w : ℂ) : ‖z‖*‖w‖*cos (w.arg-z.arg)=z.re*w.re+z.im*w.im := by
  rw [cos_sub,←Complex.norm_mul_cos_arg z,←Complex.norm_mul_cos_arg w,←Complex.norm_mul_sin_arg z,←Complex.norm_mul_sin_arg w];ring

theorem origin_exact : depth law 0=(97199999:ℝ)/194400000 := by
  rw [←exact_fraction,←angular_coverage amp_le,←angular_marginal,
    Measure.map_prod_map _ _ Complex.measurable_arg Complex.measurable_arg,
    map_measureReal_apply (Complex.measurable_arg.prodMap Complex.measurable_arg) obtuse_meas]
  unfold depth
  apply measureReal_congr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (law.ae_ne 0),
    measurePreserving_snd.quasiMeasurePreserving.ae (law.ae_ne 0)] with p h₁ h₂
  apply propext
  change ((_ - (0:ℂ).re)*(_-_) + (_ - (0:ℂ).im)*(_-_) ≤ 0) ↔ cos (p.2.arg-p.1.arg)≤0
  simp only [Complex.zero_re,Complex.zero_im,sub_zero,←dot_angle]
  have hp := mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₂)
  constructor
  · intro h;by_contra! hn;exact (not_lt_of_ge h) (mul_pos hp hn)
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le

end FifthDisk
end

section
namespace FifthDisk
open Real
def line (z v : ℂ) (t : ℝ) := z + (t:ℂ)*v
def q₁ (w v : ℂ) := 2 * ((star w)*v).re
def q₂ (v : ℂ) := 2*‖v‖^2
def p₁ (w v : ℂ) := (5*w^4*v).re
def p₂ (w v : ℂ) := (20*w^3*v^2).re
def h₁ (w v : ℂ) := (p₁ w v - (w^5).re*q₁ w v)*exp (-Complex.normSq w)
def h₂ (w v : ℂ) := (p₂ w v-2*p₁ w v*q₁ w v+(w^5).re*((q₁ w v)^2-q₂ v))*exp (-Complex.normSq w)
theorem line_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (line z v) v t := by
  unfold line
  convert ((hasDerivAt_id t).ofReal_comp.mul_const v).const_add z using 1 <;> simp
theorem line_re_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (line z v u).re) v.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (line_deriv z v t)
theorem line_im_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (line z v u).im) v.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (line_deriv z v t)
theorem q_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => Complex.normSq (line z v u)) (q₁ (line z v t) v) t := by
  have a := line_re_deriv z v t
  have b := line_im_deriv z v t
  convert (a.mul a).add (b.mul b) using 1
  · rfl
  · simp [q₁,Complex.mul_re];ring
theorem q₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => q₁ (line z v u) v) (q₂ v) t := by
  have a := line_re_deriv z v t
  have b := line_im_deriv z v t
  unfold q₁
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  convert ((a.mul_const v.re).add (b.mul_const v.im)).const_mul 2 using 1
  rw [q₂,←Complex.normSq_eq_norm_sq];rfl
theorem p_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => ((line z v u)^5).re) (p₁ (line z v t) v) t := by
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
  convert (line_deriv z v t).pow 5 using 1 <;> norm_num [p₁] <;> ring
theorem p₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => p₁ (line z v u) v) (p₂ (line z v t) v) t := by
  unfold p₁ p₂
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
  convert (((line_deriv z v t).pow 4).const_mul 5).mul_const v using 1 <;> norm_num <;> ring
theorem h_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => h (line z v u)) (h₁ (line z v t) v) t := by
  convert (p_deriv z v t).mul (q_deriv z v t).neg.exp using 1
  · rfl
  · unfold h₁;simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply];ring
theorem h₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => h₁ (line z v u) v) (h₂ (line z v t) v) t := by
  convert ((p₁_deriv z v t).sub ((p_deriv z v t).mul (q₁_deriv z v t))).mul (q_deriv z v t).neg.exp using 1
  · rfl
  · unfold h₂;simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply];ring

theorem radial_mono_bound {r : ℝ} (hr : 0≤r) (n : ℕ) :
    r^(2*n+1) * exp (-r^2) ≤ (n+1).factorial := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  by_cases low : r ≤ 1
  · have a := pow_le_one₀ hr (n:=2*n+1) low
    exact a.trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n+1)) (one_le_exp (sq_nonneg _)))
  · have a := Real.pow_div_factorial_le_exp (r^2) (sq_nonneg r) (n+1)
    rw [div_le_iff₀ (by positivity)] at a
    rw [←pow_mul,show 2*(n+1)=2*n+1+1 by omega,pow_succ] at a
    exact (le_mul_of_one_le_right (pow_nonneg hr _) (le_of_not_ge low)).trans (by simpa [mul_comm] using a)

theorem h₂_bound (w v : ℂ) : |h₂ w v|≤268*‖v‖^2 := by
  let r := ‖w‖
  let s := ‖v‖
  have hp : |(w^5).re|≤r^5 := by rw [←norm_pow];exact Complex.abs_re_le_norm _
  have h₁p : |p₁ w v| ≤ 5*r^4*s := by
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_mul,norm_pow];norm_num [r,s]
  have h₂p : |p₂ w v| ≤ 20*r^3*s^2 := by
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_mul,norm_pow,norm_pow];norm_num [r,s]
  have hq : |q₁ w v|≤2*r*s := by
    rw [q₁,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [r,s,norm_mul] using Complex.abs_re_le_norm ((star w)*v)
  have q₀ : 0≤q₂ v := by unfold q₂;positivity
  have a : |2*p₁ w v*q₁ w v| ≤ 2*(5*r^4*s)*(2*r*s) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  have b : |(q₁ w v)^2 - q₂ v| ≤ (2*r*s)^2+2*s^2 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_of_nonneg q₀]
    unfold q₂
    gcongr
  have c : |(w^5).re*((q₁ w v)^2-q₂ v)|≤r^5*((2*r*s)^2+2*s^2) := by
    rw [abs_mul];gcongr
  have d := abs_add_le (p₂ w v-2*p₁ w v*q₁ w v) ((w^5).re*((q₁ w v)^2-q₂ v))
  have e := abs_sub (p₂ w v) (2*p₁ w v*q₁ w v)
  have bnd : |p₂ w v-2*p₁ w v*q₁ w v+(w^5).re*((q₁ w v)^2-q₂ v)| ≤ (20*r^3+22*r^5+4*r^7)*s^2 := by linarith
  have r₃ := radial_mono_bound (norm_nonneg w) 1
  have r₅ := radial_mono_bound (norm_nonneg w) 2
  have r₇ := radial_mono_bound (norm_nonneg w) 3
  change r^3 * exp (-r^2) ≤ _ at r₃
  change r^5 * exp (-r^2) ≤ _ at r₅
  change r^7 * exp (-r^2) ≤ _ at r₇
  norm_num [Nat.factorial] at r₃ r₅ r₇
  unfold h₂
  rw [abs_mul,abs_of_pos (exp_pos _),Complex.normSq_eq_norm_sq]
  apply (mul_le_mul_of_nonneg_right bnd (exp_pos _).le).trans
  change _*exp (-r^2) ≤ 268*s^2
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
  linarith

def logSlope (w v : ℂ) := -(q₁ w v)/2 + eps*h₁ w v/(1+eps*h w)
def logCurvature (w v : ℂ) := -‖v‖^2 + eps*h₂ w v/(1+eps*h w) - (eps*h₁ w v/(1+eps*h w))^2
theorem factor_pos (w : ℂ) : 0 < 1+eps*h w := by
  have := (abs_le.mp (abs_h w)).1
  unfold eps;linarith
theorem log_split (w : ℂ) : log (density w)= -Complex.normSq w/2-log (2*π)+log (1+eps*h w) := by
  rw [density,log_mul (by unfold gaussian;positivity) (factor_pos w).ne',gaussian,log_div (exp_pos _).ne' (by positivity),log_exp];norm_num
theorem log_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => log (density (line z v u))) (logSlope (line z v t) v) t := by
  simp only [log_split]
  exact ((((q_deriv z v t).neg.div_const 2).sub_const _).add
    ((((h_deriv z v t).const_mul eps).const_add 1).log (factor_pos _).ne'))
theorem logSlope_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => logSlope (line z v u) v) (logCurvature (line z v t) v) t := by
  convert ((q₁_deriv z v t).neg.div_const 2).add (((h₁_deriv z v t).const_mul eps).div
    (((h_deriv z v t).const_mul eps).const_add 1) (factor_pos _).ne') using 1
  · rfl
  · unfold logCurvature q₂
    field_simp [(factor_pos _).ne'];ring

/-- The Hessian of the actual logarithmic density has curvature at most −1/2 along each unit line. -/
theorem strong_log_concavity (z v : ℂ) (t : ℝ) :
    deriv (deriv (fun u => log (density (line z v u)))) t ≤ -(1/2)*‖v‖^2 := by
  rw [show deriv (fun u => log (density (line z v u))) = (fun u => logSlope (line z v u) v) from funext (fun u => (log_deriv z v u).deriv),
    (logSlope_deriv z v t).deriv]
  have h0 := (abs_le.mp (abs_h (line z v t))).1
  have h2 := (abs_le.mp (h₂_bound (line z v t) v)).2
  have a : eps*h₂ (line z v t) v /(1+eps*h (line z v t)) ≤ (1/2)*‖v‖^2 := by
    rw [div_le_iff₀ (factor_pos _)]
    unfold eps
    nlinarith [mul_nonneg (sq_nonneg ‖v‖) (show 0≤h (line z v t)+6 by linarith)]
  unfold logCurvature
  linarith [sq_nonneg (eps*h₁ (line z v t) v / (1+eps*h (line z v t)))]
end FifthDisk
end

section
namespace FifthDisk
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def scale : ℝ := (√2)⁻¹
theorem scale_sq : scale^2=1/2 := by unfold scale;rw [inv_pow,Real.sq_sqrt (by norm_num)];ring
theorem scale_sq_c : ((scale:ℂ))^2=1/2 := by rw [←Complex.ofReal_pow,scale_sq];push_cast;rfl
def mixing (p : ℂ × ℂ) : ℂ × ℂ := (↑scale*(p.1+p.2),↑scale*(p.1-p.2))
theorem mixing_invol : Function.Involutive mixing := by
  intro p
  apply Prod.ext
  · dsimp [mixing];linear_combination (norm:=ring_nf) (2*p.1)*scale_sq_c
  · dsimp [mixing];linear_combination (norm:=ring_nf) (2*p.2)*scale_sq_c
theorem mixing_sum (p : ℂ × ℂ) : Complex.normSq (mixing p).1+Complex.normSq (mixing p).2=Complex.normSq p.1+Complex.normSq p.2 := by
  simp only [mixing,map_mul,Complex.normSq_ofReal,Complex.normSq_add,Complex.normSq_sub]
  linear_combination (norm:=ring_nf) (2*(Complex.normSq p.1+Complex.normSq p.2))*scale_sq
def mixingLinear : WithLp 2 (ℂ × ℂ) →ₗ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun p := WithLp.toLp 2 (mixing p.ofLp)
  map_add' a b := by
    apply WithLp.ofLp_injective 2;apply Prod.ext <;> dsimp [mixing] <;> ring
  map_smul' c a := by
    apply WithLp.ofLp_injective 2;apply Prod.ext <;> dsimp [mixing] <;> ring
def mixingIso : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toLinearEquiv := LinearEquiv.ofInvolutive mixingLinear (fun x => by
    apply WithLp.ofLp_injective 2;exact mixing_invol x.ofLp)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2,←Complex.normSq_eq_norm_sq]
    exact mixing_sum x.ofLp
theorem mixing_preserving : MeasurePreserving mixing := by
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp (mixingIso.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ))

def baseLaw : Measure ℂ := volume.withDensity (fun z : ℂ => ENNReal.ofReal (gaussian z))

theorem gaussian_meas : Measurable gaussian := by unfold gaussian;fun_prop
theorem gaussian_pos (w : ℂ) : 0<gaussian w := by unfold gaussian;positivity
theorem product_invariant (p : ℂ × ℂ) : gaussian (mixing p).1*gaussian (mixing p).2=gaussian p.1*gaussian p.2 := by
  unfold gaussian
  rw [div_mul_div_comm,div_mul_div_comm,←exp_add,←exp_add]
  congr 2
  linarith [mixing_sum p]
theorem hit_mixing (x : ℂ) (p : ℂ × ℂ) : mixing p ∈ diskSet x ↔ ‖p.1-↑(2*scale)*x‖≤‖p.2‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  change (_-x.re)*(_-x.re)+(_-x.im)*(_-x.im)≤0 ↔ _
  simp only [mixing,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply,zero_mul,sub_zero,add_zero]
  have e (t : ℝ) : 2*scale^2*t=t := by rw [scale_sq];ring
  constructor <;> intro h
  · linear_combination (norm:=ring_nf) 2*h - e (p.1.re^2 + p.1.im^2) + e (p.2.re^2+p.2.im^2) + 2*e (x.re^2+x.im^2) <;> norm_num
  · linear_combination (norm:=ring_nf) h/2 + e (p.1.re^2 + p.1.im^2)/2 - e (p.2.re^2+p.2.im^2)/2 - e (x.re^2+x.im^2) <;> norm_num

theorem radial_tail {b d : ℝ} (hb : 0<b) (hd : 0≤d) :
    (∫ r in Ioi d, r*exp (-b*r^2))=exp (-b*d^2)/(2*b) := by
  let F := fun r : ℝ => -exp (-b*r^2)/(2*b)
  have derivative (r : ℝ) : HasDerivAt F (r*exp (-b*r^2)) r := by
    convert (((((hasDerivAt_id r).pow 2).const_mul (-b)).exp).neg.div_const (2*b)) using 1
    · rfl
    · change r*exp (-b*r^2)= -(exp (-b*r^2)*(-b*((2:ℝ)*r^(2-1)*1)))/(2*b)
      field_simp [hb.ne'];ring
  have t : Tendsto (fun r : ℝ => exp (-b*r^2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_lt_zero.mpr hb))
  have eq := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=d) (fun r _ => derivative r)
    (fun r hr => mul_nonneg (hd.trans hr.le) (exp_pos _).le)
    (show Tendsto F atTop (𝓝 0) by simpa [F] using t.neg.div_const (2*b))
  simpa [F,neg_div] using eq
theorem radial_integral {b d : ℝ} (hb : 0<b) (hd : 0≤d) :
    (∫⁻ w : ℂ, if d≤‖w‖ then ENNReal.ofReal (exp (-b*Complex.normSq w)) else 0) =
    ENNReal.ofReal (π/b*exp (-b*d^2)) := by
  rw [←Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ arc, ENNReal.ofReal p.1 * (if d≤‖Complex.polarCoord.symm p‖ then _ else 0))=_
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod (show MeasurableSet arc from measurableSet_Ioo))
    (g:=fun p : ℝ × ℝ => if d≤p.1 then ENNReal.ofReal (p.1*exp (-b*p.1^2)) else 0) (fun p hp => by
      dsimp only
      rw [Complex.normSq_eq_norm_sq,Complex.norm_polarCoord_symm,abs_of_nonneg hp.1.le]
      split_ifs <;> simp [ENNReal.ofReal_mul hp.1.le]),
    Measure.volume_eq_prod ℝ ℝ,setLIntegral_prod_symm _ (Measurable.aemeasurable (Measurable.ite (measurableSet_le measurable_const measurable_fst) (by fun_prop) measurable_const))]
  simp only [lintegral_const,Measure.restrict_apply_univ,arc,Real.volume_Ioo]
  have inn : (∫⁻ r in Ioi (0:ℝ), if d≤r then ENNReal.ofReal (r*exp (-b*r^2)) else 0) =
      ENNReal.ofReal (exp (-b*d^2)/(2*b)) := by
    rw [←radial_tail hb hd,ofReal_integral_eq_lintegral_ofReal _ (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=d))] with r hr
      exact mul_nonneg (hd.trans hr.le) (exp_pos _).le)]
    · change (∫⁻ r in Ioi (0:ℝ), (Ici d).indicator (fun r => ENNReal.ofReal (r*exp (-b*r^2))) r)=_
      rw [lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
      apply setLIntegral_congr
      filter_upwards [volume.ae_ne d] with r h
      simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Ioi]
      apply propext;constructor
      · intro hr;exact lt_of_le_of_ne hr.1 h.symm
      · intro hr;exact ⟨hr.le,hd.trans_lt hr⟩
    · have mm := (moment_int 1 hb).mono_set (Ioi_subset_Ioi hd)
      unfold mono IntegrableOn at mm
      simpa only [pow_one] using mm
  rw [inn,←ENNReal.ofReal_mul (by positivity)]
  congr 1;field_simp;ring

def eGaussian (w : ℂ) := ENNReal.ofReal (gaussian w)
def expo (u : ℝ) := ENNReal.ofReal (exp u)
theorem expo_add (u v : ℝ) : expo (u+v)=expo u*expo v := by unfold expo;rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le]
theorem eGaussian_eq (w : ℂ) : eGaussian w=ENNReal.ofReal (1/(2*π))*expo (-(1/2)*Complex.normSq w) := by
  unfold eGaussian expo gaussian
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1;rw [show -(1/2)*Complex.normSq w= -Complex.normSq w/2 by ring];ring
theorem gaussian_tail {d : ℝ} (hd : 0≤d) :
    (∫⁻ w : ℂ, if d≤‖w‖ then eGaussian w else 0)=expo (-d^2/2) := by
  have eq (w : ℂ) : (if d≤‖w‖ then eGaussian w else 0) = ENNReal.ofReal (1/(2*π))*
      (if d≤‖w‖ then expo (-(1/2)*Complex.normSq w) else 0) := by split_ifs <;> simp [eGaussian_eq]
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,show (∫⁻ w : ℂ, if d≤‖w‖ then expo (-(1/2)*Complex.normSq w) else 0)=_ from radial_integral (by norm_num : (0:ℝ)<1/2) hd,
    ←ENNReal.ofReal_mul (by positivity)]
  unfold expo;congr 1;rw [show -(1/2)*d^2= -d^2/2 by ring];field_simp <;> ring
theorem gaussian_convolution (c : ℂ) :
    (∫⁻ z : ℂ, eGaussian z * expo (-‖z-c‖^2/2)) = ENNReal.ofReal (1/2*exp (-Complex.normSq c/4)) := by
  let k := 1/(2*π)*exp (-Complex.normSq c/4)
  have eq (z : ℂ) : eGaussian z * expo (-‖z-c‖^2/2) = ENNReal.ofReal k * expo (-Complex.normSq (z-c/2)) := by
    rw [eGaussian_eq, mul_assoc,←expo_add]
    have pair : -(1/2)*Complex.normSq z + -‖z-c‖^2/2 = -Complex.normSq c/4 + -Complex.normSq (z-c/2) := by
      rw [←Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply,Complex.div_ofNat_re,Complex.div_ofNat_im];ring
    rw [pair,expo_add,←mul_assoc];unfold expo;rw [←ENNReal.ofReal_mul (by positivity)]
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have changevar : (∫⁻ z : ℂ, expo (-Complex.normSq (z-c/2)))=∫⁻ z : ℂ, expo (-Complex.normSq z) := by
    exact lintegral_add_right_eq_self (fun z : ℂ => expo (-Complex.normSq z)) (-(c/2))
  have mass := radial_integral (b:=1) (d:=0) (by norm_num) (by norm_num)
  simp only [norm_nonneg,if_true,neg_one_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,exp_zero,div_one,mul_one] at mass
  rw [changevar,show (∫⁻ z : ℂ, expo (-Complex.normSq z))=ENNReal.ofReal π from mass,
    ←ENNReal.ofReal_mul (show 0≤k by dsimp [k];positivity)]
  congr 1;dsimp [k];field_simp <;> ring

theorem gaussian_event (x : ℂ) :
    (baseLaw.prod baseLaw) (diskSet x)=ENNReal.ofReal ((1/2)*exp (-Complex.normSq x/2)) := by
  let F (p : ℂ × ℂ) := (diskSet x).indicator (fun p : ℂ × ℂ => eGaussian p.1*eGaussian p.2) p
  have gmeas : Measurable eGaussian := gaussian_meas.ennreal_ofReal
  have Fmeas : Measurable F := ((gmeas.comp measurable_fst).mul (gmeas.comp measurable_snd)).indicator (disk_meas x)
  rw [baseLaw,prod_withDensity gaussian_meas.ennreal_ofReal gaussian_meas.ennreal_ofReal,withDensity_apply _ (disk_meas x),←lintegral_indicator (disk_meas x),←Measure.volume_eq_prod ℂ ℂ]
  change (∫⁻ p, F p)=_
  rw [←mixing_preserving.lintegral_comp Fmeas]
  let c : ℂ := ↑(2*scale)*x
  have point (p : ℂ × ℂ) : F (mixing p) = eGaussian p.1*(if ‖p.1-c‖≤‖p.2‖ then eGaussian p.2 else 0) := by
    by_cases yes : mixing p ∈ diskSet x
    · have chk : ‖p.1-c‖≤‖p.2‖ := (hit_mixing _ _).mp yes
      simp only [F,Set.indicator_of_mem yes,if_pos chk];unfold eGaussian;rw [←ENNReal.ofReal_mul (gaussian_pos _).le,←ENNReal.ofReal_mul (gaussian_pos _).le,product_invariant]
    · have chk : ¬‖p.1-c‖≤‖p.2‖ := fun e => yes ((hit_mixing _ _).mpr e)
      simp [F,yes,chk]
  simp_rw [point]
  rw [Measure.volume_eq_prod ℂ ℂ,lintegral_prod _ (by
    apply Measurable.aemeasurable;exact (gmeas.comp measurable_fst).mul (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (gmeas.comp measurable_snd) measurable_const))]
  have inn (w : ℂ) : (∫⁻ y : ℂ, eGaussian w*(if ‖w-c‖≤‖y‖ then eGaussian y else 0))=eGaussian w*expo (-‖w-c‖^2/2) := by
    rw [lintegral_const_mul' _ _ (show eGaussian w≠⊤ from ENNReal.ofReal_ne_top),gaussian_tail (norm_nonneg _)]
  simp_rw [inn]
  rw [gaussian_convolution]
  congr 3
  dsimp [c];rw [map_mul,Complex.normSq_ofReal]
  linear_combination (norm:=ring_nf) -(Complex.normSq x)*scale_sq
theorem gaussian_depth (x : ℂ) : depth baseLaw x = 1/2*exp (-Complex.normSq x/2) := by
  unfold depth Measure.real
  rw [gaussian_event,ENNReal.toReal_ofReal (by positivity)]
end FifthDisk
end

section
namespace FifthDisk
open Real Set MeasureTheory
open scoped ENNReal
theorem perturbation_upper (x : ℂ) : depth law x ≤ ((1006/1000:ℝ)^2)*depth baseLaw x := by
  let k : ℝ := 1006/1000
  have hk : 0≤k := by norm_num [k]
  have point (w : ℂ) : ENNReal.ofReal (density w)≤ENNReal.ofReal k*eGaussian w := by
    rw [eGaussian,←ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    unfold density;rw [mul_comm k]
    exact mul_le_mul_of_nonneg_left (by dsimp [k,eps];linarith [(abs_le.mp (abs_h w)).2]) (gaussian_pos _).le
  have h : (law.prod law) (diskSet x) ≤ ENNReal.ofReal (k^2)*((baseLaw.prod baseLaw) (diskSet x)) := by
    unfold law baseLaw
    rw [prod_withDensity density_meas.ennreal_ofReal density_meas.ennreal_ofReal,prod_withDensity gaussian_meas.ennreal_ofReal gaussian_meas.ennreal_ofReal,
      withDensity_apply _ (disk_meas x),withDensity_apply _ (disk_meas x),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    apply (mul_le_mul' (point p.1) (point p.2)).trans_eq
    rw [ENNReal.ofReal_pow hk];unfold eGaussian;ring
  have bd : ENNReal.ofReal (k^2)*((baseLaw.prod baseLaw) (diskSet x))≠⊤ := by rw [gaussian_event];finiteness
  have th := ENNReal.toReal_mono bd h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg k),depth,Measure.real] using th
/-- Every point at least 1/2 away from zero has strictly smaller depth than the origin. -/
theorem exterior_below {x : ℂ} (hx : 1/2≤‖x‖) : depth law x < depth law 0 := by
  rw [origin_exact]
  apply (perturbation_upper x).trans_lt
  rw [gaussian_depth,Complex.normSq_eq_norm_sq]
  have expbd : exp (-‖x‖^2/2) ≤ 8/9 := by
    rw [neg_div,show -(‖x‖^2/2) = -(‖x‖^2/2) by rfl,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    have := add_one_le_exp (‖x‖^2/2)
    nlinarith [sq_nonneg (‖x‖-1/2)]
  linarith
end FifthDisk
end

section
namespace FifthDisk
open Set MeasureTheory Real Filter
open scoped ENNReal Topology

def kernel (b : ℝ) (z : ℂ) := exp (-b*Complex.normSq z)/(2*π)
theorem kernel_pos (b : ℝ) (z : ℂ) : 0<kernel b z := by unfold kernel;positivity
theorem ker_gaussian (z : ℂ) : kernel (1/2) z=gaussian z := by unfold kernel gaussian;norm_num;congr 2;ring
theorem ker_psi (z : ℂ) : kernel (3/2) z=exp (-Complex.normSq z)*gaussian z := by
  rw [←ker_gaussian,kernel,kernel,←mul_div_assoc,←exp_add];congr 2;ring
theorem ker_deriv (b : ℝ) (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => kernel b (line z v u)) ((-b*q₁ (line z v t) v)*kernel b (line z v t)) t := by
  convert (((q_deriv z v t).const_mul (-b)).exp.div_const (2*π)) using 1
  · rfl
  · unfold kernel;ring
def g₁ (w v : ℂ) := -(q₁ w v/2)*gaussian w
def g₂ (w v : ℂ) := ((q₁ w v/2)^2-q₂ v/2)*gaussian w
def psi (w : ℂ) := (w^5).re*kernel (3/2) w
def psi₁ (w v : ℂ) := (p₁ w v-3/2*q₁ w v*(w^5).re)*kernel (3/2) w
def psi₂ (w v : ℂ) := (p₂ w v-3*q₁ w v*p₁ w v+((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re)*kernel (3/2) w
theorem gauss_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => gaussian (line z v u)) (g₁ (line z v t) v) t := by
  simp only [←ker_gaussian]
  convert ker_deriv (1/2) z v t using 1
  unfold g₁;rw [ker_gaussian];ring
theorem gauss₁_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => g₁ (line z v u) v) (g₂ (line z v t) v) t := by
  convert ((q₁_deriv z v t).div_const 2).neg.mul (gauss_deriv z v t) using 1
  · rfl
  · simp only [Pi.neg_apply];unfold g₁ g₂;ring
theorem psi_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => psi (line z v u)) (psi₁ (line z v t) v) t := by
  convert (p_deriv z v t).mul (ker_deriv (3/2) z v t) using 1
  · rfl
  · unfold psi₁;ring
theorem psi₁_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => psi₁ (line z v u) v) (psi₂ (line z v t) v) t := by
  convert ((p₁_deriv z v t).sub (((q₁_deriv z v t).const_mul (3/2)).mul (p_deriv z v t))).mul (ker_deriv (3/2) z v t) using 1
  · rfl
  · simp only [Pi.sub_apply,Pi.mul_apply];unfold psi₂;ring
theorem density_split (w : ℂ) : density w=gaussian w+eps*psi w := by unfold density psi h;rw [ker_psi];ring

theorem even_power_bound {r : ℝ} (hr : 0≤r) (k : ℕ) (hk : 0<k) :
    r^(2*k)*exp (-r^2) ≤ ((k:ℝ)/(27/10))^k := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have h : r^2≤(k:ℝ)*exp (r^2/k-1) := by
    have hh := add_one_le_exp (r^2/k-1)
    have aux := mul_le_mul_of_nonneg_left hh hk'.le
    calc r^2 = (k:ℝ)*(r^2/k-1+1) := by field_simp <;> ring
         _ ≤ _ := aux
  have b := pow_le_pow_left₀ (sq_nonneg r) h k
  rw [mul_pow,←exp_nat_mul,←pow_mul] at b
  rw [show (k:ℝ)*(r^2/k-1)=r^2-k by field_simp <;> ring,exp_sub,←mul_div_assoc] at b
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have ka : exp (k:ℝ)=exp 1^k := by rw [←exp_nat_mul];simp
  rw [ka,mul_div_right_comm] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [←div_pow]
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  linarith [exp_one_gt_d9]
theorem odd_from_even {r l u : ℝ} (hr : 0≤r) (k : ℕ)
    (hl : r^(2*k)*exp (-r^2)≤l) (hu : r^(2*(k+1))*exp (-r^2)≤u) :
    r^(2*k+1)*exp (-r^2)≤(l+u)/2 := by
  rw [show 2*(k+1)=2*k+2 by omega,pow_add] at hu
  rw [pow_succ]
  nlinarith [mul_nonneg (sq_nonneg (r-1)) (mul_nonneg (pow_nonneg hr (2*k)) (exp_pos (-r^2)).le)]
theorem profile_bounds {r : ℝ} (hr : 0≤r) :
    r^3*exp (-r^2)≤1/2 ∧ r^4*exp (-r^2)≤3/5 ∧ r^5*exp (-r^2)≤1 ∧
    r^6*exp (-r^2)≤7/5 ∧ r^7*exp (-r^2)≤7/2 := by
  have e₁ := even_power_bound hr 1 (by norm_num)
  have e₂ := even_power_bound hr 2 (by norm_num)
  have e₃ := even_power_bound hr 3 (by norm_num)
  have e₄ := even_power_bound hr 4 (by norm_num)
  have o₃ := odd_from_even hr 1 e₁ e₂
  have o₅ := odd_from_even hr 2 e₂ e₃
  have o₇ := odd_from_even hr 3 e₃ e₄
  norm_num at *
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem jet_polys (w v : ℂ) (hv : ‖v‖=1) :
    |(w^5).re|≤‖w‖^5 ∧ |p₁ w v|≤5*‖w‖^4 ∧ |p₂ w v|≤20*‖w‖^3 ∧ |q₁ w v|≤2*‖w‖ ∧ q₂ v=2 := by
  refine ⟨(Complex.abs_re_le_norm _).trans_eq (norm_pow _ _),?_,?_,?_,by simp [q₂,hv]⟩
  · apply (Complex.abs_re_le_norm _).trans_eq;rw [norm_mul,norm_mul,norm_pow,hv];norm_num
  · apply (Complex.abs_re_le_norm _).trans_eq;rw [norm_mul,norm_mul,norm_pow,norm_pow,hv];norm_num
  · unfold q₁;rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_star,hv,mul_one])
theorem psi_jet_bounds (w v : ℂ) (hv : ‖v‖=1) :
    |psi w|≤gaussian w ∧ |psi₁ w v|≤8*gaussian w ∧ |psi₂ w v|≤80*gaussian w := by
  obtain ⟨hp,hp₁,hp₂,hq,hq₂⟩ := jet_polys w v hv
  obtain ⟨e₃,e₄,e₅,e₆,e₇⟩ := profile_bounds (norm_nonneg w)
  let r := ‖w‖
  have a : |3/2*q₁ w v*(w^5).re|≤(3/2)*(2*r)*r^5 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)];gcongr
  have b : |3*q₁ w v*p₁ w v|≤3*(2*r)*(5*r^4) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)];gcongr
  have c : |(3/2*q₁ w v)^2-3/2*q₂ v|≤((3/2)*(2*r))^2+3 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),hq₂]
    norm_num;gcongr
  have d : |((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re|≤(((3/2)*(2*r))^2+3)*r^5 := by
    rw [abs_mul];gcongr
  have b₁ : |p₁ w v-3/2*q₁ w v*(w^5).re|≤5*r^4+3*r^6 := by
    linarith [abs_sub (p₁ w v) (3/2*q₁ w v*(w^5).re)]
  have b₂ : |p₂ w v-3*q₁ w v*p₁ w v + ((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re| ≤ 20*r^3+33*r^5+9*r^7 := by
    linarith [abs_add_le (p₂ w v-3*q₁ w v*p₁ w v) (((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re),abs_sub (p₂ w v) (3*q₁ w v*p₁ w v)]
  unfold psi psi₁ psi₂
  simp only [abs_mul,abs_of_pos (kernel_pos _ _),ker_psi,←mul_assoc]
  rw [Complex.normSq_eq_norm_sq]
  simp only [abs_of_pos (exp_pos _),abs_of_pos (gaussian_pos _)]
  refine ⟨?_,?_,?_⟩
  · conv_rhs => rw [←one_mul (gaussian w)]
    apply mul_le_mul_of_nonneg_right _ (gaussian_pos _).le
    exact (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans e₅
  · apply mul_le_mul_of_nonneg_right _ (gaussian_pos _).le
    apply (mul_le_mul_of_nonneg_right b₁ (exp_pos _).le).trans
    dsimp [r];linarith
  · apply mul_le_mul_of_nonneg_right _ (gaussian_pos _).le
    apply (mul_le_mul_of_nonneg_right b₂ (exp_pos _).le).trans
    dsimp [r];linarith

theorem kernel_gap (w : ℂ) : gaussian w = exp (-(‖w‖/2)^2)*kernel (1/4) w := by
  rw [←ker_gaussian];unfold kernel;rw [←mul_div_assoc,←exp_add,Complex.normSq_eq_norm_sq];congr 2;ring
theorem gaussian_jet_bounds (w v : ℂ) (hv : ‖v‖=1) :
    |g₁ w v|≤2*kernel (1/4) w ∧ |g₂ w v|≤3*kernel (1/4) w := by
  obtain ⟨_,_,_,hq,hq₂⟩ := jet_polys w v hv
  let r := ‖w‖/2
  have hr : 0≤r := by dsimp [r];positivity
  have e₂ := even_power_bound hr 1 (by norm_num)
  norm_num at e₂
  have e₀ : exp (-r^2)≤1 := by rw [←exp_zero];apply exp_le_exp.mpr;linarith [sq_nonneg r]
  have a : |q₁ w v/2|≤‖w‖ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have b : |(q₁ w v/2)^2-q₂ v/2|≤‖w‖^2+1 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,hq₂];norm_num;simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  have r₀ : ‖w‖*exp (-r^2)≤2 := by
    have poly := mul_nonneg (sq_nonneg (r-1)) (exp_pos (-r^2)).le
    change ‖w‖*exp (-r^2)≤2
    rw [show ‖w‖=2*r by dsimp [r];ring];linarith
  have r₂ : (‖w‖^2+1)*exp (-r^2)≤3 := by rw [show ‖w‖=2*r by dsimp [r];ring];linarith
  unfold g₁ g₂
  simp only [abs_mul,abs_neg,abs_of_pos (gaussian_pos _),kernel_gap,←mul_assoc,abs_of_pos (exp_pos _),abs_of_pos (kernel_pos _ _)]
  exact ⟨mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans r₀) (kernel_pos _ _).le,
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right b (exp_pos _).le).trans r₂) (kernel_pos _ _).le⟩
end FifthDisk
end

section
namespace FifthDisk
open Real Filter MeasureTheory Set
open scoped ENNReal Topology
theorem kernel_lintegral {b : ℝ} (hb : 0<b) :
    (∫⁻ z : ℂ, ENNReal.ofReal (kernel b z))=ENNReal.ofReal (1/(2*b)) := by
  have eq (z : ℂ) : ENNReal.ofReal (kernel b z) = ENNReal.ofReal (1/(2*π))*ENNReal.ofReal (exp (-b*Complex.normSq z)) := by
    rw [←ENNReal.ofReal_mul (by positivity)];unfold kernel;congr 1;ring
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have m := radial_integral hb (d:=0) (by norm_num)
  simp only [norm_nonneg,ite_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,exp_zero,mul_one] at m
  rw [m,←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp
theorem kernel_integrable {b : ℝ} (hb : 0<b) : Integrable (kernel b) := by
  refine ⟨(show Continuous (kernel b) by unfold kernel;fun_prop).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => (kernel_pos b z).le)),kernel_lintegral hb]
  exact ENNReal.ofReal_lt_top
theorem kernel_integral {b : ℝ} (hb : 0<b) : (∫ z : ℂ, kernel b z)=1/(2*b) := by
  have m := kernel_lintegral hb
  rw [←ofReal_integral_eq_lintegral_ofReal (kernel_integrable hb) (ae_of_all _ (fun z => (kernel_pos b z).le))] at m
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun z => (kernel_pos _ z).le)) (by positivity)).mp m
theorem kernel_compare (w : ℂ) {a b : ℝ} (hab : a≤b) : kernel b w≤kernel a w := by
  unfold kernel;gcongr
  exact Complex.normSq_nonneg _
theorem kernel_shift (w u : ℂ) {R : ℝ} (hu : ‖u‖≤R) :
    kernel (1/4) (w+u) ≤ exp (R^2/4)*kernel (1/8) w := by
  unfold kernel;rw [←mul_div_assoc,←exp_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  have t : ‖w‖≤‖w+u‖+R := by
    have h := norm_sub_le (w+u) u
    rw [add_sub_cancel_right] at h;linarith
  have p := pow_le_pow_left₀ (norm_nonneg w) t 2
  nlinarith [sq_nonneg (‖w+u‖-R)]

def Controlled (f : ℂ→ℝ) := Continuous f ∧ ∃ C : ℝ,0≤C ∧ ∀ w,|f w|≤C*kernel (1/4) w
theorem controlled_integrable {f : ℂ→ℝ} (h : Controlled f) : Integrable f := by
  obtain ⟨hc,C,_,h⟩ := h
  exact ((kernel_integrable (by norm_num : (0:ℝ)<1/4)).const_mul C).mono' hc.aestronglyMeasurable (ae_of_all _ h)

def B (f g : ℂ→ℝ) (x : ℂ) := ∫ p : ℂ × ℂ in diskSet 0,f (p.1+x)*g (p.2+x)
theorem translated_integrable {f : ℂ→ℝ} (h : Integrable f) (x : ℂ) : Integrable (fun w => f (w+x)) :=
  (measurePreserving_add_right volume x).integrable_comp_of_integrable h
theorem B_integrable {f g : ℂ→ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℂ) :
    IntegrableOn (fun p : ℂ × ℂ => f (p.1+x)*g (p.2+x)) (diskSet 0) := by
  apply Integrable.integrableOn
  rw [Measure.volume_eq_prod ℂ ℂ]
  exact (translated_integrable hf x).mul_prod (translated_integrable hg x)
theorem abs_B {f g : ℂ→ℝ} (hf : Controlled f) (hg : Controlled g) (x : ℂ) :
    |B f g x| ≤ (∫ w : ℂ,|f w|)*(∫ w : ℂ,|g w|) := by
  unfold B;rw [←Real.norm_eq_abs];apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs,abs_mul]
  apply (setIntegral_le_integral _ (ae_of_all _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_eq
  · rw [Measure.volume_eq_prod ℂ ℂ,integral_prod_mul (fun w : ℂ => |f (w+x)|) (fun w : ℂ => |g (w+x)|)]
    rw [integral_add_right_eq_self (fun w => |f w|),integral_add_right_eq_self (fun w => |g w|)]
  · rw [Measure.volume_eq_prod ℂ ℂ]
    exact (translated_integrable (controlled_integrable hf).abs x).mul_prod (translated_integrable (controlled_integrable hg).abs x)

theorem control_bound {f : ℂ→ℝ} (hf : Controlled f) (R : ℝ) :
    ∃ L : ℝ, 0≤L ∧ ∀ w u : ℂ, ‖u‖≤R → |f (w+u)|≤L*kernel (1/8) w := by
  obtain ⟨_,K,hK,b⟩ := hf
  refine ⟨K*exp (R^2/4),by positivity,?_⟩
  intro w u hu;rw [mul_assoc]
  exact (b _).trans (mul_le_mul_of_nonneg_left (kernel_shift w u hu) hK)

theorem B_derivative {f g f' g' : ℂ→ℝ} {v : ℂ} (hf : Controlled f) (hg : Controlled g)
    (hf' : Controlled f') (hg' : Controlled g')
    (df : ∀ w t,HasDerivAt (fun u => f (line w v u)) (f' (line w v t)) t)
    (dg : ∀ w t,HasDerivAt (fun u => g (line w v u)) (g' (line w v t)) t)
    (z : ℂ) (t : ℝ) : HasDerivAt (fun u => B f g (line z v u))
    (B f' g (line z v t)+B f g' (line z v t)) t := by
  let R := ‖z‖+(|t|+1)*‖v‖
  obtain ⟨a,ha,ba⟩ := control_bound hf R
  obtain ⟨b,hb,bb⟩ := control_bound hg R
  obtain ⟨a',ha',ba'⟩ := control_bound hf' R
  obtain ⟨b',hb',bb'⟩ := control_bound hg' R
  let bound (p : ℂ × ℂ) := (a'*b+a*b')*(kernel (1/8) p.1*kernel (1/8) p.2)
  have bound_int : IntegrableOn bound (diskSet 0) := by
    apply Integrable.integrableOn;rw [Measure.volume_eq_prod ℂ ℂ]
    exact ((kernel_integrable (by norm_num : (0:ℝ)<1/8)).mul_prod (kernel_integrable (by norm_num))).const_mul _
  let F (u : ℝ) (p : ℂ × ℂ) := f (p.1+line z v u)*g (p.2+line z v u)
  let F' (u : ℝ) (p : ℂ × ℂ) := f' (p.1+line z v u)*g (p.2+line z v u)+f (p.1+line z v u)*g' (p.2+line z v u)
  have der (p : ℂ × ℂ) (u : ℝ) : HasDerivAt (fun k => F k p) (F' u p) u := by
    simpa only [F,F',line,add_assoc,Pi.mul_def] using! (df (p.1+z) u).mul (dg (p.2+z) u)
  have hm (u : ℝ) : Continuous (F u) := (hf.1.comp (continuous_fst.add continuous_const)).mul (hg.1.comp (continuous_snd.add continuous_const))
  have hm' (u : ℝ) : Continuous (F' u) := ((hf'.1.comp (continuous_fst.add continuous_const)).mul (hg.1.comp (continuous_snd.add continuous_const))).add
    ((hf.1.comp (continuous_fst.add continuous_const)).mul (hg'.1.comp (continuous_snd.add continuous_const)))
  have major (p : ℂ × ℂ) (u : ℝ) (hu : u∈Metric.ball t 1) : ‖F' u p‖≤bound p := by
    have hu' : |u|≤|t|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hu
      have a := abs_sub_le u t 0
      linarith [show |u|≤|u-t|+|t| by simpa using a]
    have huR : ‖line z v u‖≤R := by
      apply (norm_add_le _ _).trans;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      dsimp [R];gcongr
    unfold F';rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have p₁ := mul_le_mul (ba' p.1 _ huR) (bb p.2 _ huR) (abs_nonneg _) (mul_nonneg ha' (kernel_pos _ _).le)
    have p₂ := mul_le_mul (ba p.1 _ huR) (bb' p.2 _ huR) (abs_nonneg _) (mul_nonneg ha (kernel_pos _ _).le)
    unfold bound;linarith
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (bound:=bound)
    (μ:=volume.restrict (diskSet 0)) (Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun u => (hm u).aestronglyMeasurable))
    (B_integrable (controlled_integrable hf) (controlled_integrable hg) _)
    (hm' t).aestronglyMeasurable (ae_of_all _ major) bound_int
    (ae_of_all _ (fun p u _ => der p u))
  convert hh.2 using 1
  · rfl
  · exact (integral_add (B_integrable (controlled_integrable hf') (controlled_integrable hg) _)
    (B_integrable (controlled_integrable hf) (controlled_integrable hg') _)).symm

theorem line_control (v : ℂ) (hv : ‖v‖=1) :
    Controlled gaussian ∧ Controlled (g₁ · v) ∧ Controlled (g₂ · v) ∧
    Controlled psi ∧ Controlled (psi₁ · v) ∧ Controlled (psi₂ · v) := by
  have g (w : ℂ) : gaussian w ≤ kernel (1/4) w := by rw [←ker_gaussian];apply kernel_compare;norm_num
  refine ⟨⟨by unfold gaussian;fun_prop,1,by norm_num,fun w => ?_⟩,
    ⟨by unfold g₁ q₁ gaussian;fun_prop,2,by norm_num,fun w => (gaussian_jet_bounds w v hv).1⟩,
    ⟨by unfold g₂ q₁ q₂ gaussian;fun_prop,3,by norm_num,fun w => (gaussian_jet_bounds w v hv).2⟩,
    ⟨by unfold psi kernel;fun_prop,1,by norm_num,fun w => ?_⟩,
    ⟨by unfold psi₁ p₁ q₁ kernel;fun_prop,8,by norm_num,fun w => ?_⟩,
    ⟨by unfold psi₂ p₂ p₁ q₁ q₂ kernel;fun_prop,80,by norm_num,fun w => ?_⟩⟩
  · simpa only [abs_of_pos (gaussian_pos _),one_mul] using g w
  · simpa only [one_mul] using ((psi_jet_bounds w v hv).1.trans (g w))
  · exact (psi_jet_bounds w v hv).2.1.trans (mul_le_mul_of_nonneg_left (g w) (by norm_num))
  · exact (psi_jet_bounds w v hv).2.2.trans (mul_le_mul_of_nonneg_left (g w) (by norm_num))
end FifthDisk
end

section
namespace FifthDisk
open Real Filter MeasureTheory Set
open scoped ENNReal Topology
theorem Controlled.add {f g : ℂ→ℝ} (hf : Controlled f) (hg : Controlled g) : Controlled (fun w => f w+g w) := by
  obtain ⟨hfc,A,hA,bf⟩ := hf;obtain ⟨hgc,D,hD,bg⟩ := hg
  exact ⟨hfc.add hgc,A+D,by positivity,fun w => (abs_add_le _ _).trans (by rw [add_mul];exact add_le_add (bf _) (bg _))⟩
theorem Controlled.const_mul {f : ℂ→ℝ} (hf : Controlled f) (c : ℝ) : Controlled (fun w => c*f w) := by
  obtain ⟨hfc,A,hA,bf⟩ := hf
  exact ⟨continuous_const.mul hfc,|c| * A,by positivity,fun w => by rw [abs_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (bf w) (abs_nonneg _)⟩

def f₁ (w v : ℂ) := g₁ w v+eps*psi₁ w v
def f₂ (w v : ℂ) := g₂ w v+eps*psi₂ w v
theorem density_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => density (line z v u)) (f₁ (line z v t) v) t := by
  simp only [density_split];exact (gauss_deriv z v t).add ((psi_deriv z v t).const_mul eps)
theorem f₁_deriv (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u => f₁ (line z v u) v) (f₂ (line z v t) v) t :=
  (gauss₁_deriv z v t).add ((psi₁_deriv z v t).const_mul eps)
theorem density_controls (v : ℂ) (hv : ‖v‖=1) : Controlled density ∧ Controlled (f₁ · v) ∧ Controlled (f₂ · v) := by
  obtain ⟨h₀,h₁,h₂,a₀,a₁,a₂⟩ := line_control v hv
  exact ⟨(funext density_split) ▸ (h₀.add (a₀.const_mul eps)),h₁.add (a₁.const_mul eps),h₂.add (a₂.const_mul eps)⟩

theorem B_expand {f g h k : ℂ→ℝ} (hf : Controlled f) (hg : Controlled g) (hh : Controlled h) (hk : Controlled k) (c : ℝ) (x : ℂ) :
    B (fun w => f w+c*h w) (fun w => g w+c*k w) x =
    B f g x+c*(B h g x+B f k x)+c^2*B h k x := by
  let A (p : ℂ × ℂ) := f (p.1+x)*g (p.2+x)
  let D (p : ℂ × ℂ) := h (p.1+x)*g (p.2+x)
  let E (p : ℂ × ℂ) := f (p.1+x)*k (p.2+x)
  let H (p : ℂ × ℂ) := h (p.1+x)*k (p.2+x)
  have iA := B_integrable (controlled_integrable hf) (controlled_integrable hg) x
  have iD := B_integrable (controlled_integrable hh) (controlled_integrable hg) x
  have iE := B_integrable (controlled_integrable hf) (controlled_integrable hk) x
  have iH := B_integrable (controlled_integrable hh) (controlled_integrable hk) x
  change IntegrableOn A _ at iA;change IntegrableOn D _ at iD;change IntegrableOn E _ at iE;change IntegrableOn H _ at iH
  have iMain : IntegrableOn (fun p => A p + c*(D p+E p)) (diskSet 0) := iA.add ((iD.add iE).const_mul c)
  have iCross : IntegrableOn (fun p => c*(D p+E p)) (diskSet 0) := (iD.add iE).const_mul c
  unfold B
  rw [setIntegral_congr_fun (disk_meas _) (g:=fun p => (A p + c*(D p+E p))+c^2*H p) (fun p _ => by dsimp [A,D,E,H];ring),
    integral_add iMain (iH.const_mul (c^2)),integral_add iA iCross,integral_const_mul,integral_const_mul,integral_add iD iE]

theorem depth_as_B (d : ℂ→ℝ) (hc : Controlled d) (hn : ∀ w,0≤d w) (x : ℂ) :
    depth (volume.withDensity (fun w => ENNReal.ofReal (d w))) x = B d d x := by
  have md := hc.1.measurable.ennreal_ofReal
  unfold depth Measure.real
  rw [prod_withDensity md md,withDensity_apply _ (disk_meas x),←Measure.volume_eq_prod ℂ ℂ]
  have hi : Integrable (fun p : ℂ × ℂ => d p.1*d p.2) := by
    rw [Measure.volume_eq_prod ℂ ℂ];exact (controlled_integrable hc).mul_prod (controlled_integrable hc)
  simp_rw [←ENNReal.ofReal_mul (hn _)]
  rw [←ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ (fun p => mul_nonneg (hn p.1) (hn p.2))),ENNReal.toReal_ofReal (show 0≤∫ p : ℂ × ℂ in diskSet x,d p.1*d p.2 from integral_nonneg (fun p => mul_nonneg (hn p.1) (hn p.2))),
    ←integral_indicator (disk_meas x)]
  let H := (diskSet x).indicator (fun p : ℂ × ℂ => d p.1*d p.2)
  change (∫ p, H p)=_
  letI : (volume : Measure (ℂ × ℂ)).IsAddRightInvariant := by rw [Measure.volume_eq_prod];infer_instance
  rw [←integral_add_right_eq_self H ((x,x):ℂ × ℂ)]
  unfold B;rw [←integral_indicator (disk_meas 0)]
  apply integral_congr_ae;apply ae_of_all;intro p
  have point : p+(x,x)∈diskSet x ↔ p∈diskSet 0 := by simp [diskSet]
  by_cases hm : p∈diskSet 0
  · simp [H,hm,point.mpr hm]
  · have hn : p+(x,x)∉diskSet x := fun h => hm (point.mp h)
    simp only [H,Set.indicator_of_notMem hn,Set.indicator_of_notMem hm]

theorem density_B (x : ℂ) : depth law x=B density density x :=
  depth_as_B _ (density_controls 1 (by simp)).1 (fun w => (density_pos w).le) _
theorem gaussian_B (x : ℂ) : depth baseLaw x=B gaussian gaussian x :=
  depth_as_B _ (line_control 1 (by simp)).1 (fun w => (gaussian_pos w).le) _

def firstB (f f' : ℂ→ℝ) (x : ℂ) := B f' f x+B f f' x
def secondB (f f' f'' : ℂ→ℝ) (x : ℂ) := B f'' f x + 2*B f' f' x + B f f'' x
theorem B_jet {f f' f'' : ℂ→ℝ} {v : ℂ} (h : Controlled f) (h' : Controlled f') (h'' : Controlled f'')
    (d : ∀ z t,HasDerivAt (fun s => f (line z v s)) (f' (line z v t)) t)
    (d' : ∀ z t,HasDerivAt (fun s => f' (line z v s)) (f'' (line z v t)) t) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => B f f (line z v s)) (firstB f f' (line z v t)) t ∧
    HasDerivAt (fun s => firstB f f' (line z v s)) (secondB f f' f'' (line z v t)) t := by
  refine ⟨B_derivative h h h' h' d d z t,?_⟩
  convert (B_derivative h' h h'' h' d' d z t).add (B_derivative h h' h' h'' d d' z t) using 1
  · rfl
  · unfold secondB;ring
theorem norm_jet_integrals (v : ℂ) (hv : ‖v‖=1) :
    (∫ w,|gaussian w|)≤1 ∧ (∫ w,|g₁ w v|)≤4 ∧ (∫ w,|g₂ w v|)≤6 ∧
    (∫ w,|psi w|)≤1 ∧ (∫ w,|psi₁ w v|)≤8 ∧ (∫ w,|psi₂ w v|)≤80 := by
  have bd {h : ℂ→ℝ} {b c : ℝ} (hb : 0<b) (hh : ∀ w,|h w|≤c*kernel b w) :
      (∫ w,|h w|)≤c/(2*b) := by
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) ((kernel_integrable hb).const_mul c) (ae_of_all _ hh)).trans_eq
    rw [integral_const_mul,kernel_integral hb];ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp_rw [abs_of_pos (gaussian_pos _),←ker_gaussian,kernel_integral (by norm_num : (0:ℝ)<1/2)];norm_num
  · apply (bd (by norm_num : (0:ℝ)<1/4) (fun w => (gaussian_jet_bounds w v hv).1)).trans;norm_num
  · apply (bd (by norm_num : (0:ℝ)<1/4) (fun w => (gaussian_jet_bounds w v hv).2)).trans;norm_num
  · apply (bd (b:=1/2) (c:=1) (by norm_num) (fun w => by simpa only [ker_gaussian,one_mul] using (psi_jet_bounds w v hv).1)).trans;norm_num
  · apply (bd (b:=1/2) (c:=8) (by norm_num) (fun w => by simpa only [ker_gaussian,one_mul] using (psi_jet_bounds w v hv).2.1)).trans;norm_num
  · apply (bd (b:=1/2) (c:=80) (by norm_num) (fun w => by simpa only [ker_gaussian,one_mul] using (psi_jet_bounds w v hv).2.2)).trans;norm_num

theorem secondB_stability (v x : ℂ) (hv : ‖v‖=1) :
    secondB density (f₁ · v) (f₂ · v) x ≤ secondB gaussian (g₁ · v) (g₂ · v) x + 301/1000 := by
  obtain ⟨gc,g₁c,g₂c,pc,p₁c,p₂c⟩ := line_control v hv
  obtain ⟨g₀,g₁b,g₂b,p₀,p₁b,p₂b⟩ := norm_jet_integrals v hv
  have bd {a b : ℂ→ℝ} {A D : ℝ} (ac : Controlled a) (bc : Controlled b)
      (ha : (∫ w : ℂ,|a w|)≤A) (hb : (∫ w : ℂ,|b w|)≤D) : B a b x≤A*D := by
    exact (le_abs_self _).trans ((abs_B ac bc x).trans (mul_le_mul ha hb (integral_nonneg (fun _ => abs_nonneg _))
      ((integral_nonneg (fun _ => abs_nonneg _)).trans ha)))
  unfold secondB
  rw [funext density_split]
  unfold f₁ f₂
  rw [B_expand g₂c gc p₂c pc,B_expand g₁c g₁c p₁c p₁c,B_expand gc g₂c pc p₂c]
  have A := bd p₂c gc p₂b g₀
  have C := bd g₂c pc g₂b p₀
  have D := bd p₂c pc p₂b p₀
  have E := bd p₁c g₁c p₁b g₁b
  have H := bd g₁c p₁c g₁b p₁b
  have I := bd p₁c p₁c p₁b p₁b
  have J := bd pc g₂c p₀ g₂b
  have K := bd gc p₂c g₀ p₂b
  have L := bd pc p₂c p₀ p₂b
  unfold eps;linarith

theorem base_jets (v z : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    secondB gaussian (g₁ · v) (g₂ · v) (line z v t) =
        (1/2)*((q₁ (line z v t) v/2)^2-1)*exp (-Complex.normSq (line z v t)/2) := by
  obtain ⟨a,b,c,_,_,_⟩ := line_control v hv
  let G (s : ℝ) := 1/2*exp (-Complex.normSq (line z v s)/2)
  let G' (s : ℝ) := (1/2)*(-(q₁ (line z v s) v)/2)*exp (-Complex.normSq (line z v s)/2)
  have der (s : ℝ) : HasDerivAt G (G' s) s := by
    convert ((((q_deriv z v s).neg.div_const 2).exp).const_mul (1/2)) using 1
    dsimp [G'];ring
  have dd : HasDerivAt G' ((1/2)*((q₁ (line z v t) v/2)^2-1)*exp (-Complex.normSq (line z v t)/2)) t := by
    convert ((((q₁_deriv z v t).neg.div_const 2).const_mul (1/2)).mul (((q_deriv z v t).neg.div_const 2).exp)) using 1
    simp only [Pi.neg_apply,q₂,hv];ring
  have jet (s : ℝ) := B_jet a b c (gauss_deriv · v ·) (gauss₁_deriv · v ·) z s
  have hit : (fun s => B gaussian gaussian (line z v s))=G := by
    funext s;rw [←gaussian_B,gaussian_depth]
  have first : (fun s => firstB gaussian (g₁ · v) (line z v s))=G' := by
    funext s;exact (((hit ▸ (jet s).1) : HasDerivAt G _ s).unique (der s))
  have d := (jet t).2
  rw [first] at d
  exact d.unique dd

theorem inner_negative {z v : ℂ} (hv : ‖v‖=1) {t : ℝ} (ht : ‖line z v t‖≤1/2) :
    secondB density (f₁ · v) (f₂ · v) (line z v t)<0 := by
  let w := line z v t
  have b := secondB_stability v (line z v t) hv
  rw [base_jets v z hv t] at b
  obtain ⟨_,_,_,hq,_⟩ := jet_polys w v hv
  have hs : (q₁ w v/2)^2≤1/4 := by
    have a : |q₁ w v/2|≤1/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];dsimp [w] at *;linarith
    have hh := pow_le_pow_left₀ (abs_nonneg _) a 2;norm_num [sq_abs] at hh ⊢;exact hh
  have ht₂ : Complex.normSq w≤1/4 := by
    rw [Complex.normSq_eq_norm_sq];have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2;norm_num at hh;exact hh
  have ex : 7/8≤exp (-Complex.normSq w/2) := by linarith [add_one_le_exp (-Complex.normSq w/2)]
  have prod := mul_le_mul_of_nonneg_right (show (q₁ w v/2)^2-1≤ -(3/4) by linarith) (exp_pos (-Complex.normSq w/2)).le
  change secondB density (f₁ · v) (f₂ · v) w≤(1/2)*((q₁ w v/2)^2-1)*exp (-Complex.normSq w/2)+301/1000 at b
  change secondB density (f₁ · v) (f₂ · v) w<0
  linarith
end FifthDisk
end

section
namespace FifthDisk
open MeasureTheory Set Real Filter Complex
open scoped ENNReal Topology
def root : ℂ := Complex.exp (2*π*Complex.I/5)
theorem root_prim : IsPrimitiveRoot root 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
theorem root_unit : ‖root‖=1 := by
  have hp := congrArg norm root_prim.pow_eq_one
  rw [norm_pow,norm_one] at hp
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num : (5:ℕ)≠0)).mp (by simpa using hp)
theorem orbit_pow (i : ℕ) : (root^i)^5=1 := by rw [←pow_mul,mul_comm,pow_mul,root_prim.pow_eq_one,one_pow]
theorem orbit_unit (i : ℕ) : ‖root^i‖=1 := by rw [norm_pow,root_unit,one_pow]
theorem orbit_sum (v : ℂ) : (∑ i∈Finset.range 5,root^i*v)=0 := by
  rw [←Finset.sum_mul,root_prim.geom_sum_eq_zero (by norm_num),zero_mul]
theorem density_invariant {a : ℂ} (hU : ‖a‖=1) (h5 : a^5=1) (z : ℂ) : density (a*z)=density z := by
  unfold density gaussian h;simp only [Complex.normSq_eq_norm_sq,norm_mul,hU,one_mul,mul_pow,h5]
theorem disk_rotate {a : ℂ} (hU : ‖a‖=1) (p : ℂ × ℂ) : (a*p.1,a*p.2)∈diskSet 0 ↔ p∈diskSet 0 := by
  have ha : a.re^2+a.im^2=1 := by
    have e := Complex.normSq_eq_norm_sq a
    rw [hU,one_pow] at e
    simpa [Complex.normSq_apply,pow_two] using e
  simp only [diskSet,mem_setOf_eq,Complex.zero_re,Complex.zero_im,sub_zero,Complex.mul_re,Complex.mul_im]
  rw [show (a.re*p.1.re-a.im*p.1.im)*(a.re*p.2.re-a.im*p.2.im)+(a.re*p.1.im+a.im*p.1.re)*(a.re*p.2.im+a.im*p.2.re)
    =(a.re^2+a.im^2)*(p.1.re*p.2.re+p.1.im*p.2.im) by ring,ha,one_mul]
theorem depth_rotate {a : ℂ} (hU : ‖a‖=1) (h5 : a^5=1) (x : ℂ) : depth law (a*x)=depth law x := by
  let C : Circle := ⟨a,by change a ∈ Metric.sphere (0:ℂ) 1;simpa using hU⟩
  let e := (rotation C).toHomeomorph.toMeasurableEquiv
  let E := e.prodCongr e
  have hpres : MeasurePreserving E (volume : Measure (ℂ × ℂ)) volume := by
    rw [Measure.volume_eq_prod ℂ ℂ];exact (rotation C).measurePreserving.prod (rotation C).measurePreserving
  simp only [density_B,B,←integral_indicator (disk_meas 0)]
  rw [←hpres.integral_comp E.measurableEmbedding]
  apply integral_congr_ae;apply ae_of_all;intro p
  change (diskSet 0).indicator (fun q : ℂ × ℂ => density (q.1+a*x)*density (q.2+a*x)) (a*p.1,a*p.2)=_
  by_cases hp : p∈diskSet 0
  · rw [Set.indicator_of_mem ((disk_rotate hU p).mpr hp),Set.indicator_of_mem hp]
    simp only [←mul_add,density_invariant hU h5]
  · rw [Set.indicator_of_notMem (fun h => hp ((disk_rotate hU p).mp h)),Set.indicator_of_notMem hp]
theorem f₁_sum (v w : ℂ) : (∑ i∈Finset.range 5,f₁ w (root^i*v))=0 := by
  let v₀ := root^0*v
  let v₁ := root^1*v
  let v₂ := root^2*v
  let v₃ := root^3*v
  let v₄ := root^4*v
  have hsum : v₀ + v₁ + v₂ + v₃ + v₄ = 0 := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using orbit_sum v
  have zero (a : ℂ) : (a*v₀).re+(a*v₁).re+(a*v₂).re+(a*v₃).re+(a*v₄).re=0 := by
    simp only [←Complex.add_re,←mul_add,hsum,mul_zero,Complex.zero_re]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change f₁ w v₀+f₁ w v₁+f₁ w v₂+f₁ w v₃+f₁ w v₄=0
  unfold f₁ g₁ psi₁ q₁ p₁
  linear_combination (norm:=ring_nf) ((-gaussian w)-3*eps*(w^5).re*kernel (3/2) w)*(zero (star w))+
    eps*kernel (3/2) w*(zero (5*w^4))
theorem sum_slopes (v : ℂ) (hv : ‖v‖=1) :
    (∑ i∈Finset.range 5,firstB density (f₁ · (root^i*v)) 0)=0 := by
  obtain ⟨hc,_,_⟩ := density_controls v hv
  have hd (i : ℕ) : Controlled (f₁ · (root^i*v)) :=
    (density_controls _ (by rw [norm_mul,orbit_unit,hv,one_mul])).2.1
  unfold firstB B
  rw [Finset.sum_add_distrib,←integral_finsetSum _ (fun i _ => B_integrable (controlled_integrable (hd i)) (controlled_integrable hc) 0),
    ←integral_finsetSum _ (fun i _ => B_integrable (controlled_integrable hc) (controlled_integrable (hd i)) 0)]
  simp only [←Finset.sum_mul,←Finset.mul_sum,f₁_sum,zero_mul,mul_zero,integral_zero,zero_add]
theorem stationary {v : ℂ} (hv : ‖v‖=1) : firstB density (f₁ · v) 0=0 := by
  have der (d : ℂ) (hu : ‖d‖=1) : HasDerivAt (fun t : ℝ => depth law ((t:ℂ)*d)) (firstB density (f₁ · d) 0) (0:ℝ) := by
    obtain ⟨a,b,c⟩ := density_controls d hu
    simpa only [line,zero_add,Complex.ofReal_zero,zero_mul,density_B] using
      (B_jet a b c (density_deriv · d ·) (f₁_deriv · d ·) 0 0).1
  have h (i : ℕ) : firstB density (f₁ · (root^i*v)) 0=firstB density (f₁ · v) 0 := by
    have dr := der (root^i*v) (by rw [norm_mul,orbit_unit,hv,one_mul])
    have same : (fun t : ℝ => depth law ((t:ℂ)*(root^i*v)))=(fun t : ℝ => depth law ((t:ℂ)*v)) := by
      funext t;rw [mul_left_comm,depth_rotate (orbit_unit i) (orbit_pow i)]
    rw [same] at dr;exact dr.unique (der v hv)
  have s := sum_slopes v hv
  simp_rw [h] at s
  simpa using s
end FifthDisk
end

section
namespace FifthDisk
open Real MeasureTheory Set Filter
open scoped Topology
theorem inner_decreases {v : ℂ} (hv : ‖v‖=1) {r : ℝ} (hr : 0<r) (hR : r≤1/2) :
    depth law (line 0 v r)<depth law 0 := by
  obtain ⟨cf,cf',cf''⟩ := density_controls v hv
  let funD (t : ℝ) := B density density (line 0 v t)
  let slope (t : ℝ) := firstB density (f₁ · v) (line 0 v t)
  have jet (s : ℝ) := B_jet cf cf' cf'' (density_deriv · v ·) (f₁_deriv · v ·) 0 s
  have dec : StrictAntiOn slope (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) ((continuous_iff_continuousAt.mpr (fun s => (jet s).2.continuousAt)).continuousOn)
    intro s hs
    rw [(jet s).2.deriv]
    obtain ⟨ls,us⟩ := interior_subset hs
    apply inner_negative hv
    simp only [line,zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ls,hv,mul_one]
    exact us.trans hR
  have decD : StrictAntiOn funD (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) ((continuous_iff_continuousAt.mpr (fun s => (jet s).1.continuousAt)).continuousOn)
    intro s hs
    rw [(jet s).1.deriv]
    have positive : 0<s := (interior_Icc (a:=(0:ℝ)) (b:=r) ▸ hs).1
    have e := dec (left_mem_Icc.mpr hr.le) (interior_subset hs) positive
    simpa only [slope,line,Complex.ofReal_zero,zero_mul,add_zero,stationary hv] using e
  have result := decD (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  simpa only [density_B,funD,line,Complex.ofReal_zero,zero_mul,add_zero] using result
/-- Zero uniquely maximizes the disk coverage probability for the explicit fifth harmonic. -/
theorem unique_global {x : ℂ} (hx : x≠0) : depth law x<depth law 0 := by
  by_cases out : 1/2≤‖x‖
  · exact exterior_below out
  let v : ℂ := (‖x‖⁻¹ : ℝ) • x
  have hv : ‖v‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have hit : line 0 v ‖x‖=x := by
    unfold line v;rw [zero_add,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),Complex.ofReal_one,one_mul]
  rw [←hit];exact inner_decreases hv (norm_pos_iff.mpr hx) (le_of_not_ge out)
/-- Exact global probability and the equality case, with positivity, analyticity, and the
uniform logarithmic Hessian estimate for the same explicit planar density. -/
theorem explicit_maximum :
    IsProbabilityMeasure law ∧ (∀ w, 0<density w ∧ AnalyticAt ℝ density w) ∧
    (∀ z v t, deriv (deriv (fun u => log (density (line z v u)))) t ≤ -(1/2)*‖v‖^2) ∧
    (⨆ x : ℂ,depth law x)=(97199999:ℝ)/194400000 ∧
    (∀ x : ℂ, depth law x=(97199999:ℝ)/194400000 ↔ x=0) ∧
    (⨆ x : ℂ,depth law x)<1/2 := by
  have best (x : ℂ) : depth law x≤depth law 0 := by rcases eq_or_ne x 0 with rfl|h;exact le_rfl;exact (unique_global h).le
  have eq : (⨆ x : ℂ,depth law x)=depth law 0 := le_antisymm (ciSup_le best) (le_ciSup ⟨_,Set.forall_mem_range.mpr best⟩ 0)
  refine ⟨inferInstance,fun w => ⟨density_pos w,density_analytic w⟩,strong_log_concavity,eq.trans origin_exact,?_,?_⟩
  · intro x;rw [←origin_exact];constructor
    · intro e;by_contra! h;exact (unique_global h).ne e
    · rintro rfl;rfl
  · rw [eq,origin_exact];norm_num
end FifthDisk
end
