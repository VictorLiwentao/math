module
public import SolvedProblems.BoxFourierFeatures
public import Mathlib.Analysis.Distribution.TemperateGrowth
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
theorem base_growth (d : ℕ) (r : ℝ) : (fun ξ : V d => (base ξ)^r).HasTemperateGrowth := by
  have h₁ := Function.hasTemperateGrowth_one_add_norm_sq_rpow (V d) r
  have h₂ : (fun ξ : V d => (2*Real.pi) • ξ).HasTemperateGrowth := by fun_prop
  have h := h₁.comp h₂
  convert h using 1
  ext ξ
  change (base ξ)^r=(1+‖(2*Real.pi) • ξ‖^2)^r
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  unfold base;congr 1;ring
theorem sqrt_weight {d} (ξ : V d) :
    Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4)=Real.sqrt (C d) := by
  have sq : (Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4))^2=C d := by
    rw [mul_pow,Real.sq_sqrt (w_pos ξ).le,←Real.rpow_natCast ((base ξ)^((d+1:ℝ)/4)) 2,
      ←Real.rpow_mul (base_pos ξ).le,w,mul_assoc,←Real.rpow_add (base_pos ξ)]
    norm_num;ring_nf
    simp
  nlinarith [Real.sq_sqrt (C_pos d).le,Real.sqrt_nonneg (C d),
    mul_pos (Real.sqrt_pos.mpr (w_pos ξ)) (Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4))]
theorem schwartz_spectrum {d} (g : SchwartzMap (V d) ℂ) : MemLp (spectrumVec (g : V d→ℂ)) 2 := by
  let m := fun ξ : V d => (base ξ)^((d+1:ℝ)/4)
  let G := SchwartzMap.smulLeftCLM ℂ m g
  have ht : m.HasTemperateGrowth := base_growth _ _
  have h := (G.memLp 2 volume).const_smul ((Real.sqrt (C d))⁻¹)
  apply (memLp_congr_ae (ae_of_all _ fun ξ => ?_)).mp h
  rw [Pi.smul_apply]
  change (Real.sqrt (C d))⁻¹ • ((SchwartzMap.smulLeftCLM ℂ m g) ξ)=_
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  unfold spectrumVec
  simp only [Complex.real_smul,Complex.ofReal_inv]
  have id := congrArg (fun z : ℝ => (z:ℂ)) (sqrt_weight ξ)
  push_cast at id
  change (↑(Real.sqrt (C d)))⁻¹*((m ξ:ℂ)*g ξ)=g ξ/(Real.sqrt (w ξ):ℂ)
  rw [←id];field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4)).ne']
  ring
theorem energy_explicit {d} (f : V d→ℂ) : FourierEnergy f =
    (∫ ξ : V d,(base ξ)^((d+1:ℝ)/2)*‖f ξ‖^2)/C d := by
  rw [←integral_div]
  apply integral_congr_ae;filter_upwards with ξ
  rw [w,Real.rpow_neg (base_pos ξ).le]
  field_simp [(C_pos d).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/2)).ne']
theorem schwartz_ratio_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ)
    (onS : ∀ x∈S,g x=1) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) :
    r ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d := by
  let f := 𝓕 g
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  have bound := spectral_ratio (S:=S) f.integrable (schwartz_spectrum f)
    (fun x hx => show (𝓕⁻ (f : V d→ℂ) x).re=1 from by rw [show (𝓕⁻ (f : V d→ℂ) x)=g x from congrFun inv x,onS x hx];rfl) hr
  exact bound.trans_eq (energy_explicit _)
theorem schwartz_bddAbove {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ) (onS : ∀ x∈S,g x=1) :
    BddAbove (FirstMagnitude.ratios S 1) := ⟨_,fun _ h => schwartz_ratio_upper g onS h⟩
theorem schwartz_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ) (onS : ∀ x∈S,g x=1) :
    FirstMagnitude.magnitude S 1 ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d :=
  csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => schwartz_ratio_upper g onS h)
end BoxFourier
