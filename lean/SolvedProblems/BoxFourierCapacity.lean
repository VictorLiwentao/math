module
public import SolvedProblems.BoxFourierPhysical
public import SolvedProblems.BoxFourierConvolution
public import SolvedProblems.BoxFourierSmooth
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter FourierTransform
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff
theorem bounded_interpolator {d} {S : Set (V d)} (hs : Bornology.IsBounded S) :
    ∃ v : H d, interpolate feature S v := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs
  let b : ContDiffBump (0 : V d) := ⟨max r 1,max r 1+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),by linarith⟩
  let g : SchwartzMap (V d) ℂ := (b.hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f := 𝓕 g
  have h := schwartz_spectrum f
  refine ⟨h.toLp _,fun x hx => ?_⟩
  rw [vec_eval f.integrable h]
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  rw [show 𝓕⁻ (f : V d→ℂ) x=g x from congrFun inv x]
  change b x=1
  exact b.one_of_mem_closedBall ((Metric.closedBall_subset_closedBall (le_max_left r 1)) (hr hx))

/-- Exact spectral capacity for the magnitude supremum over signed finite tests. -/
theorem fourier_capacity {d} {S : Set (V d)} (hs : Bornology.IsBounded S) :
    ∃ f : V d→ℂ, Integrable f ∧ MemLp (spectrumVec f) 2 ∧
      (∀ x∈S,(𝓕⁻ f x).re=1) ∧ FirstMagnitude.magnitude S 1=FourierEnergy f ∧
      ∀ g : V d→ℂ, Integrable g → MemLp (spectrumVec g) 2 →
        (∀ x∈S,(𝓕⁻ g x).re=1) → FourierEnergy f≤FourierEnergy g := by
  obtain ⟨v,onS,eq,minimal⟩ := spectral_minimizer S (bounded_interpolator hs)
  let f := spectralDensity v
  have ae := spectrum_density_ae v
  have h := (memLp_congr_ae ae).mpr (Lp.memLp v)
  have id : h.toLp _=v := Lp.ext (h.coeFn_toLp.trans ae)
  have E : ‖v‖^2=FourierEnergy f := id ▸ vec_norm h
  refine ⟨f,density_integrable v,h,fun x hx => (density_eval v x).trans (onS x hx),eq.trans E,?_⟩
  intro g hg h₂ hS
  exact E.symm.le.trans ((minimal (h₂.toLp _) (fun x hx => (vec_eval hg h₂ x).trans (hS x hx))).trans_eq (vec_norm h₂))

theorem neg_integrable {d} {E : Type*} [NormedAddCommGroup E] {f : V d→E} (hf : Integrable f) :
    Integrable (fun ξ => f (-ξ)) := (Measure.measurePreserving_neg volume).integrable_comp_emb measurableEmbedding_neg |>.mpr hf

theorem density_energy {d} (v : H d) : (∫ ξ,‖v ξ‖^2) = ‖v‖^2 := by
  rw [←@real_inner_self_eq_norm_sq (H d) _ _ _,MeasureTheory.L2.inner_def]
  simp [real_inner_self_eq_norm_sq]
theorem smooth_interpolator {S : Set (V 5)} (hs : Bornology.IsBounded S) {δ : ℝ} (hδ : 0<δ) :
    ∃ u : V 5→ℝ, ContDiff ℝ ∞ u ∧
      (∀ x, (∀ y ∈ Metric.closedBall 0 δ, x-y∈S) → u x=1) ∧
      (∀ j≤3,∀ i : Fin j→Fin 5, Integrable (fun x => ‖BoxSobolev.coordinateDerivative u i x‖^2)) ∧
      BoxSobolev.physicalEnergy u≤64*π^2*FirstMagnitude.magnitude S 1 := by
  obtain ⟨v,hv,mag,_⟩ := spectral_minimizer S (bounded_interpolator hs)
  obtain ⟨η,ηd,ηc,ηp,ηi,ηs⟩ := exists_normalized_mollifier (d:=5) hδ
  let G : SchwartzMap (V 5) ℂ := (ηc.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ηd)
  let g := 𝓕⁻ G
  let q := fun ξ : V 5 => spectralDensity v (-ξ)
  let f := fun ξ : V 5 => q ξ*g ξ
  have q₁ : Integrable q := neg_integrable (density_integrable v)
  have fm : AEStronglyMeasurable f := q₁.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable
  have m₁ (n : ℕ) : Integrable (fun ξ => ‖ξ‖^n*‖f ξ‖) := by
    apply (q₁.norm.const_mul (SchwartzMap.seminorm ℝ n 0 g)).mono'
      (((continuous_norm.pow n).aestronglyMeasurable).mul fm.norm)
    exact ae_of_all _ fun ξ => by
      change ‖‖ξ‖^n*‖f ξ‖‖≤_
      rw [Real.norm_of_nonneg (by positivity),show ‖f ξ‖=‖q ξ‖*‖g ξ‖ from norm_mul _ _]
      nlinarith only [mul_le_mul_of_nonneg_right (SchwartzMap.norm_pow_mul_le_seminorm ℝ g n ξ) (norm_nonneg (q ξ))]
  have gcoe (ξ : V 5) : g ξ=𝓕⁻ (G : V 5→ℂ) ξ := congrFun (SchwartzMap.fourierInv_coe G) ξ
  have gbound (ξ : V 5) : ‖g ξ‖≤1 := by
    rw [gcoe]
    rw [Real.fourierInv_eq_fourier_neg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
    calc
      _ = ∫ x, η x := integral_congr_ae (ae_of_all _ fun x => by change ‖(η x:ℂ)‖=η x;simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ηp x)])
      _ = _ := ηi
  have v₂ := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have hi := (neg_integrable v₂).const_mul (C 5)
  have dom (ξ : V 5) : (base ξ)^3*‖f ξ‖^2 ≤ C 5*‖v (-ξ)‖^2 := by
    have hw : (base ξ)^3*w (-ξ)=C 5 := by
      unfold w;rw [show -(((5:ℕ)+1:ℝ)/2)=-(3:ℝ) by norm_num,Real.rpow_neg (base_pos _).le,show (base (-ξ))^(3:ℝ)=(base (-ξ))^3 from Real.rpow_natCast _ 3]
      rw [show base (-ξ)=base ξ by simp [base]];field_simp [(base_pos ξ).ne']
    have z : ‖q ξ‖^2=w (-ξ)*‖v (-ξ)‖^2 := by
      simp [q,spectralDensity,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le]
    rw [show ‖f ξ‖=‖q ξ‖*‖g ξ‖ from norm_mul _ _,mul_pow,z,←mul_assoc,←mul_assoc,hw]
    exact mul_le_of_le_one_right (by positivity [C_pos 5]) (by nlinarith only [sq_nonneg (1-‖g ξ‖),mul_le_mul_of_nonneg_right (gbound ξ) (norm_nonneg (g ξ)),gbound ξ])
  have hfin : Integrable (fun ξ => (base ξ)^3*‖f ξ‖^2) :=
    hi.mono' (((by unfold base;fun_prop : Measurable (fun ξ : V 5 => (base ξ)^3)).aestronglyMeasurable).mul (fm.norm.pow 2))
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity [base_pos ξ])];exact dom ξ)
  obtain ⟨us,u₂,ue⟩ := smooth_energy f fm m₁ hfin
  refine ⟨_,us,?_,u₂,ue.trans ?_⟩
  · intro x hx
    have eq := fourier_convolve q G q₁ G.integrable x
    simp_rw [←gcoe] at eq
    change 𝓕 f x=_ at eq
    rw [eq]
    have hval (y : V 5) : (𝓕 q (x-y)).re=inner ℝ v (feature (x-y)) := by
      rw [←Real.fourierInv_eq_fourier_comp_neg (spectralDensity v)];exact density_eval _ _
    have sub (y : V 5) : (G y * 𝓕 q (x-y)).re=η y := by
      change ((η y:ℂ)*_).re=η y
      rw [Complex.re_ofReal_mul,hval]
      by_cases h : η y=0
      · simp [h]
      · rw [hv _ (hx y (ηs h)),mul_one]
    have Fint : Integrable (fun y => G y*𝓕 q (x-y)) := by
      have qc : Continuous (𝓕 q) := by
        rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr q₁)]
        exact (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr q₁).toLp).continuous
      apply (G.integrable.norm.mul_const (∫ ξ, ‖q ξ‖)).mono' (G.continuous.mul (qc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact ae_of_all _ fun y => by change ‖G y*𝓕 q (x-y)‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm q _) (norm_nonneg _)
    change RCLike.re (∫ y,G y*𝓕 q (x-y))=1
    rw [←integral_re Fint];simpa only [show ∀ z : ℂ,RCLike.re z=z.re from fun _ => rfl,sub] using ηi
  · rw [mag,←C_five]
    calc
      _ ≤ ∫ ξ, C 5*‖v (-ξ)‖^2 := integral_mono hfin hi dom
      _ = _ := by rw [integral_const_mul,integral_neg_eq_self (fun ξ : V 5 => ‖v ξ‖^2) volume,density_energy]
end BoxFourier
