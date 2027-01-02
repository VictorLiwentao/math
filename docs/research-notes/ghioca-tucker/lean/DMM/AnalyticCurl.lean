import DMM.AnalyticRank
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The (1,0)-part of d on a two-variable patch. We use twice the usual
Wirtinger derivative throughout. A smooth density pulled back from a
complex line has commuting derivatives after multiplication by an
antiholomorphic weight. -/
noncomputable section
namespace DMM.BT
open Complex Function
open scoped ContDiff ComplexConjugate

abbrev Test := Patch → ℂ

def grad (z : Test) (a : Patch) (x : Patch) := fderiv ℂ z x a
def dz (a : Patch) (φ : Test) (x : Patch) :=
  fderiv ℝ φ x a - I * fderiv ℝ φ x (I • a)
def dbar (a : Patch) (φ : Test) (x : Patch) :=
  fderiv ℝ φ x a + I * fderiv ℝ φ x (I • a)

def flux (z c : Test) (W : ℂ → ℂ) (a : Patch) : Test :=
  (W ∘ z * grad z a) * (conjCLE ∘ c)

variable {z c f g : Test} {W : ℂ → ℂ} {x : Patch}

lemma grad_smooth (hz : ContDiffAt ℂ 2 z x) (a : Patch) : ContDiffAt ℂ 1 (grad z a) x :=
  (hz.fderiv_right (m := 1) (by exact le_rfl)).clm_apply contDiffAt_const

lemma grad_comm (hz : ContDiffAt ℂ 2 z x) (a b : Patch) :
    grad (grad z a) b x = grad (grad z b) a x := by
  have h := (hz.fderiv_right (m := 1) (by exact le_rfl)).differentiableAt one_ne_zero
  unfold grad
  rw [fderiv_clm_apply h (differentiableAt_const a),
    fderiv_clm_apply h (differentiableAt_const b)]
  simpa using (hz.isSymmSndFDerivAt (by simp)).eq b a

lemma dz_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Patch) :
    dz a (f*g) x = dz a f x * g x + f x * dz a g x := by
  simp only [dz,fderiv_mul hf hg,add_apply,
    smul_apply,smul_eq_mul]
  ring

lemma real_apply (L : Patch →L[ℂ] ℂ) (a : Patch) : L.restrictScalars ℝ a = L a := rfl

lemma dz_hol (hf : DifferentiableAt ℂ f x) (a : Patch) : dz a f x = 2 * grad f a x := by
  simp only [dz,grad,hf.fderiv_restrictScalars ℝ,real_apply,
    map_smul,smul_eq_mul,← mul_assoc,I_mul_I]
  ring

lemma dz_anti (hc : DifferentiableAt ℂ c x) (a : Patch) : dz a (conjCLE ∘ c) x = 0 := by
  have h := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (hc.hasFDerivAt.restrictScalars ℝ)).fderiv
  change fderiv ℝ (conjCLE ∘ c) x = _ at h
  simp only [dz,h,ContinuousLinearMap.comp_apply,real_apply,
    ContinuousLinearEquiv.coe_coe,conjCLE_apply,map_smul,smul_eq_mul,map_mul,conj_I]
  linear_combination (conj (fderiv ℂ c x a)) * I_mul_I

lemma dz_real_linear (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a - I * L (I*a) = a * (L 1 - I * L I) := by
  have e (w : ℂ) : L w = (w.re:ℂ)*L 1 + (w.im:ℂ)*L I := by
    rw [← Complex.real_smul,← Complex.real_smul,← map_smul,← map_smul,← map_add]
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  rw [e a,e (I*a),I_mul_re,I_mul_im,ofReal_neg]
  linear_combination (L 1 - I * L I) * (re_add_im a) + (a.im:ℂ) * L I * I_mul_I

lemma dz_comp (hz : DifferentiableAt ℂ z x) (hW : DifferentiableAt ℝ W (z x)) (a : Patch) :
    dz a (W ∘ z) x = grad z a x * (fderiv ℝ W (z x) 1 - I * fderiv ℝ W (z x) I) := by
  simp only [dz,grad,fderiv_comp x hW (hz.restrictScalars ℝ),hz.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.comp_apply,real_apply,map_smul,smul_eq_mul]
  exact dz_real_linear _ _

lemma flux_smooth (hz : ContDiffAt ℂ 2 z x) (hc : ContDiffAt ℂ 1 c x)
    (hW : ContDiff ℝ 1 W) (a : Patch) : ContDiffAt ℝ 1 (flux z c W a) x :=
  ((hW.contDiffAt.comp x ((hz.of_le (by simp : (1:ℕ∞ω) ≤ 2)).restrict_scalars ℝ)).mul
    ((grad_smooth hz a).restrict_scalars ℝ)).mul
    (conjCLE.contDiff.contDiffAt.comp x (hc.restrict_scalars ℝ))

lemma flux_deriv (hz : ContDiffAt ℂ 2 z x) (hc : ContDiffAt ℂ 1 c x)
    (hW : ContDiff ℝ 1 W) (a b : Patch) :
    dz b (flux z c W a) x = (grad z b x * (fderiv ℝ W (z x) 1 - I * fderiv ℝ W (z x) I) *
      grad z a x + W (z x) * (2 * grad (grad z a) b x)) * conj (c x) := by
  have d := hz.differentiableAt (by simp)
  have h := hW.differentiable one_ne_zero (z x)
  have v := h.comp x (d.restrictScalars ℝ)
  have u := (grad_smooth hz a).differentiableAt one_ne_zero
  have l := hc.differentiableAt one_ne_zero
  have b' := conjCLE.differentiableAt.comp x (l.restrictScalars ℝ)
  rw [flux,dz_mul (v.mul (u.restrictScalars ℝ)) b',dz_mul v (u.restrictScalars ℝ),
    dz_comp d h,dz_hol u,dz_anti l,mul_zero,add_zero]
  rfl

theorem flux_comm (hz : ContDiffAt ℂ 2 z x) (hc : ContDiffAt ℂ 1 c x)
    (hW : ContDiff ℝ 1 W) (a b : Patch) :
    dz b (flux z c W a) x = dz a (flux z c W b) x := by
  rw [flux_deriv hz hc hW,flux_deriv hz hc hW,grad_comm hz a b]
  ring

end DMM.BT
