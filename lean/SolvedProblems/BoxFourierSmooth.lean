module
public import SolvedProblems.BoxFourierPolynomial
public import SolvedProblems.BoxFourierPlancherel
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Set Filter FourierTransform VectorFourier
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff
def signedField {d j} (i : Fin j→Fin d) (q : V d→ℂ) (ξ : V d) : ℂ :=
  (-1)^j*multiplier i ξ*q ξ
theorem signedField_norm {d j} (i : Fin j→Fin d) (q : V d→ℂ) (ξ : V d) :
    ‖signedField i q ξ‖=‖multiplier i ξ*q ξ‖ := by simp [signedField,norm_mul]
theorem powCoord {d j} (i : Fin j→Fin d) (q : V d→ℂ) (ξ : V d) :
    fourierPowSMulRight (innerSL ℝ) q ξ j (fun k => BoxSobolev.unit d (i k))=signedField i q ξ := by
  have eq (k : Fin j) : (innerSL ℝ ξ) (BoxSobolev.unit d (i k))=ξ (i k) := by
    change inner ℝ ξ (EuclideanSpace.single (i k) 1)=_;simp [EuclideanSpace.inner_single_right]
  simp only [fourierPowSMulRight_apply,eq,
    mul_one,map_one,smul_eq_mul,Complex.real_smul,Complex.ofReal_prod,signedField,multiplier]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp_rw [show ∀ a : ℂ,(2*↑π*a)*I=(2*↑π*I)*a by intro a;ring,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [neg_eq_neg_one_mul (2*↑π*I),mul_pow];ring
theorem multiplier_le {d j} (i : Fin j→Fin d) (hj : j≤3) (ξ : V d) :
    ‖multiplier i ξ‖^2 ≤ (base ξ)^3 := by
  calc
    _ ≤ ∑ k : Fin j→Fin d, ‖multiplier k ξ‖^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖multiplier k ξ‖) (Finset.mem_univ i)
    _ = _ := sum_multiplier ξ
    _ ≤ (base ξ)^j := pow_le_pow_left₀ (by positivity) (by unfold base;linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by unfold base;exact le_add_of_nonneg_right (by positivity)) hj
theorem coordinate_fourier {d j} (i : Fin j→Fin d) (q : V d→ℂ) (hq : AEStronglyMeasurable q)
    (hm : ∀ n : ℕ,Integrable (fun v => ‖v‖^n*‖q v‖)) :
    BoxSobolev.coordinateDerivative (𝓕 q) i=𝓕 (signedField i q) := by
  ext1 x
  unfold BoxSobolev.coordinateDerivative
  rw [Real.iteratedFDeriv_fourier (N:=⊤) (fun n _ => hm n) hq (by simp),
    Real.fourier_continuousMultilinearMap_apply (integrable_fourierPowSMulRight _ (hm j) hq)]
  simp only [powCoord]
theorem smooth_energy {d} (q : V d→ℂ) (hq : AEStronglyMeasurable q)
    (hm : ∀ n : ℕ,Integrable (fun v => ‖v‖^n*‖q v‖)) (hw : Integrable (fun ξ => (base ξ)^3*‖q ξ‖^2)) :
    ContDiff ℝ ∞ (fun x => (𝓕 q x).re) ∧
    (∀ j≤3,∀ i : Fin j→Fin d, Integrable (fun x => ‖BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x‖^2)) ∧
    BoxSobolev.physicalEnergy (fun x => (𝓕 q x).re) ≤ ∫ ξ,(base ξ)^3*‖q ξ‖^2 := by
  have smooth : ContDiff ℝ ∞ (𝓕 q) := Real.contDiff_fourier (fun n _ => hm n)
  have eq (j : ℕ) (i : Fin j→Fin d) (x : V d) :
      BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x=(𝓕 (signedField i q) x).re := by
    rw [←coordinate_fourier i q hq hm]
    change iteratedFDeriv ℝ j (Complex.reCLM ∘ 𝓕 q) x _=_
    rw [Complex.reCLM.iteratedFDeriv_comp_left smooth.contDiffAt (by simp)];rfl
  have one (j : ℕ) (hj : j≤3) (i : Fin j→Fin d) :
      Integrable (fun ξ => ‖multiplier i ξ*q ξ‖^2) ∧
      Integrable (fun x => ‖BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x‖^2) ∧
      (∫ x, ‖BoxSobolev.coordinateDerivative (fun x => (𝓕 q x).re) i x‖^2) ≤ ∫ ξ,‖multiplier i ξ*q ξ‖^2 := by
    have ha : AEStronglyMeasurable (signedField i q) :=
      ((by unfold multiplier;fun_prop : Measurable (fun ξ : V d => (-1:ℂ)^j*multiplier i ξ)).aestronglyMeasurable.mul hq)
    have h₁ : Integrable (signedField i q) := by
      have t := integrable_fourierPowSMulRight (innerSL ℝ) (hm j) hq
      simpa only [ContinuousMultilinearMap.apply_apply,powCoord] using (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V d) ℂ (fun k => BoxSobolev.unit d (i k))).integrable_comp t
    have hi : Integrable (fun ξ => ‖signedField i q ξ‖^2) := by
      apply hw.mono' (ha.norm.pow 2)
      exact ae_of_all _ fun ξ => by
        change ‖‖signedField i q ξ‖^2‖≤_
        rw [Real.norm_of_nonneg (sq_nonneg _),signedField_norm,norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (multiplier_le i hj ξ) (sq_nonneg _)
    obtain ⟨h₂,he⟩ := classical_plancherel _ h₁ ((memLp_two_iff_integrable_sq_norm ha).mpr hi)
    have ht := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
    have dom (x : V d) : ‖(𝓕 (signedField i q) x).re‖^2≤‖𝓕 (signedField i q) x‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _
    have hsmall : Integrable (fun x => ‖(𝓕 (signedField i q) x).re‖^2) :=
      ht.mono' ((Complex.continuous_re.comp_aestronglyMeasurable h₂.aestronglyMeasurable).norm.pow 2)
        (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using dom x)
    simp_rw [eq]
    simp only [signedField_norm] at hi he
    exact ⟨hi,hsmall,(integral_mono hsmall ht dom).trans_eq he⟩
  refine ⟨Complex.reCLM.contDiff.comp smooth,fun j hj i => (one j hj i).2.1,?_⟩
  rw [(weighted_energy q (fun j hj i => (one j hj i).1)).2,BoxSobolev.physicalEnergy]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (one j (by simp at hj;omega) i).2.2) (Nat.cast_nonneg _)
end BoxFourier
