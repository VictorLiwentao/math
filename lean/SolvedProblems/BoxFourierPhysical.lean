module
public import SolvedProblems.BoxFourierTests
public import SolvedProblems.BoxFourierPlancherel
public import SolvedProblems.BoxFourierPolynomial
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal
def spectralDensity {d} (v : H d) (ξ : V d) : ℂ := (Real.sqrt (w ξ):ℂ)*v ξ
theorem sqrt_L2 (d : ℕ) : MemLp (fun ξ : V d => (Real.sqrt (w ξ):ℂ)) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable;fun_prop)]
  simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le] using w_int d
theorem density_integrable {d} (v : H d) : Integrable (spectralDensity v) :=
  memLp_one_iff_integrable.mp (MemLp.mul (r:=1) (sqrt_L2 d) (Lp.memLp v))
theorem spectrum_density_ae {d} (v : H d) : spectrumVec (spectralDensity v) =ᵐ[volume] v :=
  ae_of_all _ fun ξ => by unfold spectrumVec spectralDensity;field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']
theorem density_eval {d} (v : H d) (x : V d) :
    (𝓕⁻ (spectralDensity v) x).re=inner ℝ v (feature x) := by
  have e := spectrum_density_ae v
  have hf := (memLp_congr_ae e).mpr (Lp.memLp v)
  have id : hf.toLp _=v := Lp.ext (hf.coeFn_toLp.trans e)
  rw [←id] at ⊢
  simpa only [id] using (vec_eval (density_integrable v) hf x).symm
theorem fourier_weighted5 (ξ : V 5) (z : ℂ) :
    ‖z‖^2/w ξ=(base ξ)^3*‖z‖^2/C 5 := by
  rw [w,show -(((5:ℕ)+1:ℝ)/2) = -(3:ℝ) by norm_num,Real.rpow_neg (base_pos ξ).le,show (base ξ)^(3:ℝ)=(base ξ)^3 from Real.rpow_natCast _ 3]
  field_simp [(C_pos _).ne',(base_pos ξ).ne']

theorem physical_ratio {S : Set (V 5)} (u : V 5→ℝ)
    (D : (j:ℕ)→(Fin j→Fin 5)→V 5→ℝ) (uc : Continuous u) (ui : Integrable u)
    (onS : ∀ x∈S,u x=1) (Di : ∀ j≤3, ∀ i,Integrable (D j i))
    (Ds : ∀ j≤3, ∀ i,Integrable (fun x => (D j i x)^2))
    (Df : ∀ j≤3, ∀ i ξ, 𝓕 (fun x => (D j i x:ℂ)) ξ =
      multiplier i ξ*𝓕 (fun x => (u x:ℂ)) ξ)
    {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : (64*π^2)*r≤fieldEnergy D := by
  let U := fun x => (u x:ℂ)
  let f := 𝓕 U
  have u₁ : Integrable U := ui.ofReal
  have fc : Continuous f := by
    change Continuous (𝓕 U);rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr u₁)]
    exact (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr u₁).toLp).continuous
  have deriv (j : ℕ) (hj : j≤3) (i : Fin j→Fin 5) :
      Integrable (fun ξ => ‖multiplier i ξ*f ξ‖^2) ∧
        (∫ ξ, ‖multiplier i ξ*f ξ‖^2) = ∫ x,‖D j i x‖^2 := by
    have h₁ : Integrable (fun x => (D j i x:ℂ)) := (Di j hj i).ofReal
    have h₂ : MemLp (fun x => (D j i x:ℂ)) 2 := by
      rw [memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable]
      simpa [Complex.norm_real,Real.norm_eq_abs] using Ds j hj i
    obtain ⟨hp,he⟩ := classical_plancherel _ h₁ h₂
    have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
    change Integrable (fun ξ => ‖𝓕 (fun x => (D j i x:ℂ)) ξ‖^2) at hi
    simp_rw [Df j hj i] at hi he
    exact ⟨hi,by simpa only [Complex.norm_real] using he⟩
  obtain ⟨hfi,he⟩ := weighted_energy f (fun j hj i => (deriv j hj i).1)
  have hmem : MemLp (spectrumVec f) 2 := by
    rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable;unfold spectrumVec;fun_prop)]
    simp_rw [spectrum_sq,fourier_weighted5]
    exact hfi.div_const _
  have hi : Integrable f := by
    have h := memLp_one_iff_integrable.mp (MemLp.mul (r:=1) (sqrt_L2 5) hmem)
    apply h.congr (ae_of_all _ fun ξ => ?_)
    change (Real.sqrt (w ξ):ℂ)*(f ξ/(Real.sqrt (w ξ):ℂ))=f ξ
    field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']
  have inv : 𝓕⁻ f=U := (Complex.continuous_ofReal.comp uc).fourierInv_fourier_eq u₁ hi
  have bd := spectral_ratio hi hmem (fun x hx => by rw [inv];simp [U,onS x hx]) hr
  unfold FourierEnergy at bd
  simp_rw [fourier_weighted5] at bd
  rw [integral_div,div_eq_inv_mul] at bd
  have e : (∫ ξ, (base ξ)^3*‖f ξ‖^2)=fieldEnergy D := by
    rw [he,fieldEnergy]
    apply Finset.sum_congr rfl;intro j hj
    congr 1; apply Finset.sum_congr rfl;intro i _
    exact (deriv j (by simp at hj;omega) i).2
  rw [←e,←C_five]
  calc
    _ ≤ C 5*((C 5)⁻¹*(∫ ξ, (base ξ)^3*‖f ξ‖^2)) := mul_le_mul_of_nonneg_left bd (C_pos _).le
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (C_pos 5).ne',one_mul]
theorem physical_upper {S : Set (V 5)} (u : V 5→ℝ)
    (D : (j:ℕ)→(Fin j→Fin 5)→V 5→ℝ) (uc : Continuous u) (ui : Integrable u)
    (onS : ∀ x∈S,u x=1) (Di : ∀ j≤3, ∀ i,Integrable (D j i))
    (Ds : ∀ j≤3, ∀ i,Integrable (fun x => (D j i x)^2))
    (Df : ∀ j≤3, ∀ i ξ, 𝓕 (fun x => (D j i x:ℂ)) ξ =
      multiplier i ξ*𝓕 (fun x => (u x:ℂ)) ξ) :
    64*π^2*FirstMagnitude.magnitude S 1≤fieldEnergy D := by
  rw [mul_comm,←le_div_iff₀ (by positivity : 0<64*π^2)]
  apply csSup_le (s:=FirstMagnitude.ratios S 1) ⟨0, Or.inl rfl⟩;intro r hr
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact physical_ratio u D uc ui onS Di Ds Df hr
end BoxFourier
