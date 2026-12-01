module
public import SolvedProblems.FifthHarmonicPlaneLaw
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section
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
