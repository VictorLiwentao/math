import DMM.AnalyticCurl

/-! Hermitian symmetry of the complex Hessian of a real test function.
The real and imaginary parts of the two coordinate directions are taken
in the real tangent space of the patch. -/
noncomputable section
namespace DMM.BT
open Complex Function
open scoped ContDiff ComplexConjugate
variable {φ : Test}

def realD (a : Patch) (φ : Test) (x : Patch) := fderiv ℝ φ x a

lemma realD_real (hφ : Differentiable ℝ φ) (hr : ∀ x, conj (φ x) = φ x)
    (a x : Patch) : conj (realD a φ x) = realD a φ x := by
  have h : conjCLE ∘ φ = φ := funext hr
  have e := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hφ x).hasFDerivAt).fderiv
  change fderiv ℝ (conjCLE ∘ φ) x = _ at e
  rw [h] at e
  exact (DFunLike.congr_fun e a).symm

lemma realD_smooth (hφ : ContDiff ℝ 2 φ) (a : Patch) : ContDiff ℝ 1 (realD a φ) :=
  (hφ.fderiv_right (m := 1) (by exact le_rfl)).clm_apply contDiff_const

lemma realD_comm (hφ : ContDiff ℝ 2 φ) (a b x : Patch) :
    realD a (realD b φ) x = realD b (realD a φ) x := by
  have h := (hφ.contDiffAt (x := x)).fderiv_right (m := 1) (by exact le_rfl)
  have h' := h.differentiableAt one_ne_zero
  unfold realD
  rw [fderiv_clm_apply h' (differentiableAt_const b),
    fderiv_clm_apply h' (differentiableAt_const a)]
  simpa using (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

lemma realD_dbar (hφ : ContDiff ℝ 2 φ) (a b x : Patch) :
    realD a (dbar b φ) x = realD a (realD b φ) x + I * realD a (realD (I • b) φ) x := by
  have h (v : Patch) := (realD_smooth hφ v).differentiable one_ne_zero x
  change fderiv ℝ (fun y => realD b φ y + I * realD (I • b) φ y) x a = _
  rw [fderiv_fun_add (h b) ((h _).const_mul I),fderiv_const_mul (h _) I]
  rfl

theorem hermitian (hφ : ContDiff ℝ 2 φ) (hr : ∀ x, conj (φ x) = φ x) (a b x : Patch) :
    conj (dz a (dbar b φ) x) = dz b (dbar a φ) x := by
  have h (v w : Patch) : conj (realD v (realD w φ) x) = realD v (realD w φ) x :=
    realD_real ((realD_smooth hφ w).differentiable one_ne_zero)
      (realD_real (hφ.differentiable (by simp)) hr w) v x
  change conj (realD a (dbar b φ) x - I * realD (I • a) (dbar b φ) x) =
    realD b (dbar a φ) x - I * realD (I • b) (dbar a φ) x
  simp only [realD_dbar hφ,map_sub,map_add,map_mul,conj_I,h]
  rw [realD_comm hφ a b,realD_comm hφ a (I • b),
    realD_comm hφ (I • a) b,realD_comm hφ (I • a) (I • b)]
  ring

end DMM.BT
