module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Set Filter Topology Complex Module
open scoped FourierTransform RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false in
/-- Gaussian regularization relates the total spectral mass to the value at the origin. -/
theorem regularized_spectral_mass (f : V → ℂ) (hf : Integrable f) (hc : ContinuousAt f 0) :
    Tendsto (fun c : ℝ => ∫ w : V, exp (-(c:ℂ)⁻¹*‖w‖^2) * 𝓕 f w)
      atTop (𝓝 (f 0)) := by
  have H := Real.tendsto_integral_gaussian_smul' hf hc
  apply H.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c (hp : 0<c)
  let g (w : V) := exp (-(c:ℂ)⁻¹*‖w‖^2+2*Real.pi*I*inner ℝ (0:V) w)
  have J : Integrable g := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have B := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner J hf
  calc
    _ = ∫ w, 𝓕 g w • f w := by
      congr with w
      unfold g
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      congr 2
      · simp
      · simp; ring
    _ = ∫ w, g w • 𝓕 f w := by simpa using! B
    _ = _ := by simp [g,smul_eq_mul]

theorem integrable_spectral_density (f : V → ℂ) (hf : Integrable f) (hc : ContinuousAt f 0)
    (p : V → ℝ) (cp : Continuous p) (hp : ∀ u, 0≤p u)
    (rep : ∀ u, 𝓕 f u = (p u : ℂ)) : Integrable p := by
  let C := ∫ x, ‖f x‖
  have hC : ∀ x, p x ≤ C := fun x => by
    simpa [rep,abs_of_nonneg (hp x),C] using Real.norm_fourier_le_integral_norm f x
  let c (n : ℕ) : ℝ := n+1
  have cn (n : ℕ) : 0<c n := by dsimp [c]; positivity
  have limc : Tendsto c atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let Q (n : ℕ) (w : V) := Real.exp (-(c n)⁻¹*‖w‖^2)*p w
  have Qp (n : ℕ) (w : V) : 0 ≤ Q n w := mul_nonneg (Real.exp_pos _).le (hp _)
  have Qi (n : ℕ) : Integrable (Q n) := by
    have igauss : Integrable (fun w : V => Real.exp (-(c n)⁻¹*‖w‖^2)) :=
      .of_integral_ne_zero (by
        rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr (cn n))]
        positivity)
    apply (igauss.mul_const C).mono' (by unfold Q; fun_prop)
    filter_upwards with w
    simpa only [Q,Real.norm_eq_abs,abs_of_nonneg (Qp n w)] using
      mul_le_mul_of_nonneg_left (hC w) (Real.exp_pos _).le
  have Qlim (w : V) : Tendsto (fun n => Q n w) atTop (𝓝 (p w)) := by
    have h := (tendsto_inv_atTop_zero.comp limc).neg.mul_const (‖w‖^2)
    simpa only [Function.comp_apply,Q,neg_zero,zero_mul,Real.exp_zero,one_mul,id_eq] using (Real.continuous_exp.continuousAt.tendsto.comp h).mul_const (p w)
  have L := (regularized_spectral_mass f hf hc).comp limc
  have R : Tendsto (fun n => ∫ w,Q n w) atTop (𝓝 ((f 0).re)) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp L).congr
    intro n
    change (∫ w, exp (-(c n:ℂ)⁻¹*‖w‖^2)*𝓕 f w).re = _
    have eq (w : V) : exp (-(c n:ℂ)⁻¹*‖w‖^2)*𝓕 f w = ((Q n w:ℝ):ℂ) := by
      rw [rep]; dsimp [Q]; push_cast; rfl
    simp_rw [eq]
    rw [integral_complex_ofReal,ofReal_re]
  let F (n : ℕ) (x : V) := ENNReal.ofReal (Q n x)
  have integ (n : ℕ) : (∫⁻ x,F n x) = ENNReal.ofReal (∫ x,Q n x) :=
    (ofReal_integral_eq_lintegral_ofReal (Qi n) (.of_forall (Qp n))).symm
  have lim_mass : Tendsto (fun n => ∫⁻ x,F n x) atTop (𝓝 (ENNReal.ofReal (f 0).re)) := by
    simp_rw [integ]; exact (ENNReal.continuous_ofReal.tendsto _).comp R
  refine ⟨cp.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hp)).2 ?_⟩
  calc
    _ = ∫⁻ x, liminf (fun n => F n x) atTop := by
      apply lintegral_congr; intro x
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (Qlim x)).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le' (fun n => (Qi n).aemeasurable.ennreal_ofReal)
    _ = _ := lim_mass.liminf_eq
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The inverse transform of a positive density yields a probability characteristic function,
in the angular-frequency convention of MeasureTheory.charFun. -/
theorem probability_of_spectral_density (f : V → ℂ) (hf : Integrable f) (hc : Continuous f)
    (unit : f 0=1) (p : V → ℝ) (cp : Continuous p) (hp : ∀ u, 0≤p u)
    (rep : ∀ u, 𝓕 f u = (p u : ℂ)) :
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧ ∀ z, charFun ν z = f z := by
  have ip := integrable_spectral_density f hf hc.continuousAt p cp hp rep
  have hfi : Integrable (𝓕 f) := (funext rep) ▸ ip.ofReal
  have inv := hc.fourierInv_fourier_eq hf hfi
  have mass : (∫ u,p u)=1 := by
    have h := congrFun inv 0
    rw [Real.fourierInv_eq',unit] at h
    simp only [inner_zero_right,mul_zero,ofReal_zero,zero_mul,exp_zero,one_smul,rep,integral_complex_ofReal] at h
    exact_mod_cast h
  let μ : Measure V := volume.withDensity (fun u => ENNReal.ofReal (p u))
  haveI : IsProbabilityMeasure μ := ⟨by
    change volume.withDensity _ Set.univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal ip (.of_forall hp),mass]
    simp⟩
  let T (u : V) := (2*Real.pi) • u
  have tm : Measurable T := by unfold T; fun_prop
  refine ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff tm.aemeasurable).mpr inferInstance,fun z => ?_⟩
  rw [charFun_apply,integral_map tm.aemeasurable (by fun_prop)]
  change (∫ u, exp (↑(inner ℝ (T u) z)*I) ∂volume.withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (cp.measurable.ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [←congrFun inv z,Real.fourierInv_eq']
  apply integral_congr_ae; filter_upwards with u
  simp [T,real_inner_smul_left,ENNReal.toReal_ofReal (hp u),rep,Complex.real_smul,smul_eq_mul,mul_comm]

end BanachMagnitude
