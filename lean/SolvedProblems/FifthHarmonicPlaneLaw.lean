module
public import SolvedProblems.FifthHarmonicAngles
public import SolvedProblems.FifthHarmonicRadial
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
@[expose] public section
noncomputable section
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
