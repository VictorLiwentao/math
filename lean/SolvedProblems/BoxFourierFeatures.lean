module
public import SolvedProblems.BoxFourierKernel
public import SolvedProblems.BoxHilbertCapacity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.Inversion
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (V d))
def kernelVec {d} (x ξ : V d) := (Real.sqrt (w ξ):ℂ)*conj (phase x ξ)
theorem kernelVec_sq {d} (x ξ : V d) : ‖kernelVec x ξ‖^2=w ξ := by
  rw [kernelVec,norm_mul,Complex.norm_conj,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le]
@[fun_prop] theorem w_measurable (d : ℕ) : Measurable (w (d:=d)) := by
  unfold w base
  fun_prop
@[fun_prop] theorem phase_measurable {d} (x : V d) : Measurable (phase x) := by
  unfold phase
  fun_prop
theorem kernelVec_L2 {d} (x : V d) : MemLp (kernelVec x) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; unfold kernelVec; fun_prop)]
  simpa only [kernelVec_sq] using w_int d
def feature {d} (x : V d) : H d := (kernelVec_L2 x).toLp _
theorem feature_ae {d} (x : V d) : feature x =ᵐ[volume] kernelVec x := (kernelVec_L2 x).coeFn_toLp

theorem weighted_char_int {d} (x : V d) : Integrable (fun ξ : V d => (w ξ:ℂ)*phase x ξ) := by
  apply (w_int d).norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
theorem feature_inner {d} (x y : V d) : ⟪feature x,feature y⟫_ℝ=Real.exp (-dist x y) := by
  rw [MeasureTheory.L2.inner_def]
  have eq := congrArg Complex.re (kernel_fourier (x-y))
  change (RCLike.re (∫ ξ : V d,(w ξ:ℂ)*phase (x-y) ξ):ℝ)=_ at eq
  rw [←integral_re (weighted_char_int (x-y))] at eq
  rw [dist_eq_norm];refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards [feature_ae x,feature_ae y] with ξ hx hy
  rw [hx,hy,phase_sub]
  change (kernelVec y ξ*conj (kernelVec x ξ)).re=_
  unfold kernelVec
  have sq := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (w_pos ξ).le)
  push_cast at sq
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  change (_:ℂ).re=(_ : ℂ).re
  congr 1
  linear_combination (phase x ξ*conj (phase y ξ))*sq

def spectrumVec {d} (f : V d→ℂ) (ξ : V d) := f ξ/(Real.sqrt (w ξ):ℂ)
def FourierEnergy {d} (f : V d→ℂ) := ∫ ξ : V d,‖f ξ‖^2/w ξ
theorem spectrum_sq {d} (f : V d→ℂ) (ξ : V d) : ‖spectrumVec f ξ‖^2=‖f ξ‖^2/w ξ := by
  simp [spectrumVec,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos ξ).le]
theorem vec_norm {d} {f : V d→ℂ} (hf : MemLp (spectrumVec f) 2) :
    ‖hf.toLp _‖^2=FourierEnergy f := by
  rw [←@real_inner_self_eq_norm_sq (H d) _ _ _,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ξ eq
  rw [eq,real_inner_self_eq_norm_sq,spectrum_sq]

theorem vec_eval {d} {f : V d→ℂ} (hi : Integrable f) (hf : MemLp (spectrumVec f) 2) (x : V d) :
    ⟪hf.toLp _,feature x⟫_ℝ=(𝓕⁻ f x).re := by
  rw [real_inner_comm,MeasureTheory.L2.inner_def,Real.fourierInv_eq']
  have hh : Integrable (fun ξ : V d => phase x ξ*f ξ) := by
    apply hi.norm.mono' ((by unfold phase;fun_prop : Measurable (phase x)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
  change _=RCLike.re (∫ ξ : V d,phase x ξ*f ξ)
  rw [←integral_re hh]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,feature_ae x] with ξ eq he
  rw [eq,he]
  change (spectrumVec f ξ*conj (kernelVec x ξ)).re=(phase x ξ*f ξ).re
  unfold spectrumVec kernelVec
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  congr 1;field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']

theorem spectral_ratio {d} {S : Set (V d)} {f : V d→ℂ} (hi : Integrable f)
    (hf : MemLp (spectrumVec f) 2) (onS : ∀ x∈S,(𝓕⁻ f x).re=1)
    {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤FourierEnergy f :=
  (ratio_upper feature_inner (fun x hx => (vec_eval hi hf x).trans (onS x hx)) hr).trans_eq (vec_norm hf)

theorem spectral_minimizer {d} (S : Set (V d)) (nonempty : ∃ v : H d,interpolate feature S v) :
    ∃ v : H d,interpolate feature S v ∧ FirstMagnitude.magnitude S 1=‖v‖^2 ∧
      ∀ u : H d,interpolate feature S u → ‖v‖^2≤‖u‖^2 :=
  magnitude_minimizer feature feature_inner nonempty
end BoxFourier
