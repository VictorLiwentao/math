module
public import SolvedProblems.BoxFourierKernel
public import Mathlib.Analysis.Fourier.LpSpace
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set SchwartzMap FourierTransform
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap TemperedDistribution ContDiff
theorem fourier_l2_ae {d} (f : V d→ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 f := by
  let F := 𝓕 (h₂.toLp f)
  have ht : ∀ g : SchwartzMap (V d) ℂ, ∫ x, g x • F x = ∫ x, g x • (𝓕 f x) := by
    intro g
    have eq := congrArg (fun T : 𝓢'(V d, ℂ) => T g)
      (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
    simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at eq
    change (∫ x, (𝓕 g) x • (h₂.toLp f) x) = ∫ x, g x • F x at eq
    rw [←eq]
    calc
      _ = ∫ x, (𝓕 g) x • f x := by apply integral_congr_ae;filter_upwards [h₂.coeFn_toLp] with x hx;rw [hx]
      _ = _ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (V d))
          continuous_fourierChar continuous_inner g.integrable h₁
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp F).locallyIntegrable (by norm_num)
  · rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h₁)];exact (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr h₁).toLp).continuous.locallyIntegrable
  · intro g hg hs
    have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
    simpa using ht (hs'.toSchwartzMap hg')
theorem classical_plancherel {d} (f : V d→ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let F := 𝓕 (h₂.toLp f)
  have ae := fourier_l2_ae f h₁ h₂
  refine ⟨(memLp_congr_ae ae).mp (Lp.memLp F),?_⟩
  have eq := congrArg (fun r : ℝ => r^2) (Lp.norm_fourier_eq (h₂.toLp f))
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at eq
  simp only [real_inner_self_eq_norm_sq] at eq
  calc
    _ = ∫ x, ‖F x‖^2 := by apply integral_congr_ae;filter_upwards [ae] with x hx;rw [←hx]
    _ = _ := eq.trans (integral_congr_ae (by filter_upwards [h₂.coeFn_toLp] with x hx;rw [hx]))
end BoxFourier
