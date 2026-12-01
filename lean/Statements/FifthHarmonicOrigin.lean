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
open MeasureTheory Real

/-- For the manuscript's explicit perturbation, two independent endpoints cover the origin
with the displayed exact probability. The density is positive, real analytic and strongly
log-concave with directional curvature at most −1/2. -/
theorem explicit_origin :
    IsProbabilityMeasure law ∧ (∀ z, 0 < density z ∧ AnalyticAt ℝ density z) ∧
    (∀ z v t, deriv (deriv (fun u => log (density (line z v u)))) t ≤ -(1/2)*‖v‖^2) ∧
    depth law 0 = (97199999:ℝ)/194400000 ∧ depth law 0 < 1/2 := by
  refine ⟨inferInstance, fun z => ⟨density_pos z, density_analytic z⟩, strong_log_concavity,
    origin_exact, ?_⟩
  rw [origin_exact];norm_num
end FifthDisk
end
