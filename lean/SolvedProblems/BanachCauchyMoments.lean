module
public import SolvedProblems.NagyCauchyFourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace Topology
abbrev standardCauchy : Measure ℝ := cauchyMeasure 0 1
def cauchyMoment (p : ℝ) : ℝ := ∫ x : ℝ,|x|^p ∂standardCauchy

theorem cauchy_weight_integrable {p : ℝ} (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun x : ℝ => |x|^p*cauchyPDFReal 0 1 x) := by
  let f (r : ℝ) := r^p*(π⁻¹*(r^2+1)⁻¹)
  have cont : Continuous f := by
    have invc : Continuous (fun r : ℝ => (r^2+1)⁻¹) :=
      (show Continuous (fun r : ℝ => r^2+1) by fun_prop).inv₀ (fun r => by positivity)
    exact (continuous_rpow_const p0).mul (continuous_const.mul invc)
  have inn : IntegrableOn f (Ioc 0 1) :=
    (cont.continuousOn.integrableOn_compact (K := Icc 0 1) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have out : IntegrableOn f (Ioi 1) := by
    have bound := (integrableOn_Ioi_rpow_of_lt (show p-2 < -1 by linarith) zero_lt_one).const_mul π⁻¹
    apply bound.mono' cont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with r hr
    have rp : 0<r := lt_trans zero_lt_one hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f r from by dsimp [f];positivity)]
    change r^p*(π⁻¹*(r^2+1)⁻¹)≤π⁻¹*r^(p-2)
    rw [Real.rpow_sub rp,Real.rpow_two]
    have ii : (r^2+1)⁻¹≤(r^2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc
      _ ≤ r^p*(π⁻¹*(r^2)⁻¹) := by gcongr
      _ = _ := by ring
  have pos : IntegrableOn f (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integrableOn_union];exact ⟨inn,out⟩
  have all : Integrable (fun x : ℝ => f ‖x‖) := by
    apply (integrable_fun_norm_addHaar volume (f := f)).2
    simpa using pos
  simpa [f,Real.norm_eq_abs,cauchyPDFReal] using all

theorem cauchy_moment_integrable {p : ℝ} (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun x : ℝ => |x|^p) standardCauchy := by
  rw [standardCauchy,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_cauchyPDF _ _) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le] using cauchy_weight_integrable p0 p1

theorem cauchy_moment_pos {p : ℝ} (p0 : 0≤p) (p1 : p<1) : 0<cauchyMoment p := by
  unfold cauchyMoment standardCauchy
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le,smul_eq_mul]
  simp_rw [mul_comm (cauchyPDFReal 0 1 _)]
  apply (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (cauchyPDF_pos 0 one_ne_zero x).le)
    (cauchy_weight_integrable p0 p1)).2
  apply (show 0<volume (Ioo (1:ℝ) 2) by simp).trans_le (measure_mono _)
  intro x hx
  exact (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt (lt_trans zero_lt_one hx.1))) _) (cauchyPDF_pos 0 one_ne_zero x)).ne'

theorem abs_moment_of_char_cauchy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ,charFun μ t=(Real.exp (-|t|):ℂ)) {p : ℝ} (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun x : ℝ => |x|^p) μ ∧ 0<∫ x : ℝ,|x|^p ∂μ := by
  have eq : μ=standardCauchy := Measure.ext_of_charFun (funext fun t => (h t).trans (NagyStable.char_cauchy t).symm)
  rw [eq]
  exact ⟨cauchy_moment_integrable p0 p1,cauchy_moment_pos p0 p1⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem projection_law (ν : Measure E) [IsProbabilityMeasure ν] (N : E→ℝ)
    (hn : ∀ x,0≤N x) (hom : ∀ t x, N (t • x)=|t| * N x)
    (ch : ∀ x,charFun ν x=(Real.exp (-N x):ℂ)) (x : E) :
    ν.map (fun u => ⟪x,u⟫_ℝ)=standardCauchy.map (fun t : ℝ => N x*t) := by
  apply Measure.ext_of_charFun;funext t
  rw [charFun_map_mul,NagyStable.char_cauchy,abs_mul,abs_of_nonneg (hn x)]
  have q : charFun (ν.map (fun u => ⟪x,u⟫_ℝ)) t=charFun ν (t • x) := by
    rw [charFun_apply_real,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae;apply ae_of_all;intro u
    simp [real_inner_smul_right,real_inner_comm x u]
  rw [q,ch,hom,mul_comm]

theorem projection_moment (ν : Measure E) [IsProbabilityMeasure ν] (N : E→ℝ)
    (hn : ∀ x,0≤N x) (hom : ∀ t x,N (t • x)=|t| * N x)
    (ch : ∀ x,charFun ν x=(Real.exp (-N x):ℂ)) (x : E) {p : ℝ}
    (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun u => |⟪x,u⟫_ℝ|^p) ν ∧
    (∫ u,|⟪x,u⟫_ℝ|^p ∂ν)=cauchyMoment p*(N x)^p := by
  let g (t : ℝ) := |t|^p
  have hN (t : ℝ) : g (N x*t)=(N x)^p*g t := by simp [g,abs_mul,abs_of_nonneg (hn x),Real.mul_rpow (hn x) (abs_nonneg t)]
  have law := projection_law ν N hn hom ch x
  have meas : AEStronglyMeasurable g (ν.map (fun u => ⟪x,u⟫_ℝ)) := by unfold g;fun_prop
  have meas' : AEStronglyMeasurable g (standardCauchy.map (fun t : ℝ => N x*t)) := by unfold g;fun_prop
  constructor
  · apply (integrable_map_measure meas (by fun_prop)).mp
    rw [law]
    apply (integrable_map_measure meas' (by fun_prop)).mpr
    change Integrable (fun t : ℝ => g (N x*t)) standardCauchy
    simp_rw [hN]
    exact (cauchy_moment_integrable p0 p1).const_mul ((N x)^p)
  · change (∫ u,g (⟪x,u⟫_ℝ) ∂ν)=_
    rw [←integral_map (by fun_prop) meas,law,integral_map (by fun_prop) meas']
    change (∫ t : ℝ,g (N x*t) ∂standardCauchy)=_
    simp_rw [hN]
    rw [integral_const_mul,mul_comm]
    rfl
end BanachMagnitude
