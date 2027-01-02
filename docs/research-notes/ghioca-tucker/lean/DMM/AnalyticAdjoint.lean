import DMM.AnalyticOrder

/-! Distributional identification of the scalar Hessian entries by two
integrations by parts, first in the (1,0) and then in the (0,1) direction. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {f g : Test}

lemma dbar_parts (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 f x) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (v : Patch) :
    (∫ x, f x * dbar v g x) = - ∫ x, dbar v f x * g x := by
  let : (volume : Measure Patch).IsAddHaarMeasure := by
    change ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure
    infer_instance
  have hi := left_int hf hg hs
  have hj := right_int (fun x h => (hf x h).continuousAt) hg hs
  have h (a : Patch) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi a) (hj a) (local_product (fun x hx => (hf x hx).continuousAt) hg.continuous hs)
    (fun x hx => (hf x hx).differentiableAt one_ne_zero)
    (fun x _ => hg.differentiable one_ne_zero x)
  simp only [dbar,mul_add,add_mul,mul_assoc,mul_left_comm (f _) I]
  rw [integral_add (hj _) ((hj _).const_mul I),integral_add (hi _) ((hi _).const_mul I),
    integral_const_mul,integral_const_mul,h,h]
  ring

lemma dz_smooth (hg : ContDiff ℝ 2 g) (a : Patch) : ContDiff ℝ 1 (dz a g) :=
  let h := hg.fderiv_right (m := 1) (by exact le_rfl)
  (h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))

lemma dz_tsupport (g : Test) (a : Patch) : tsupport (dz a g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  simp [dz,fderiv_of_notMem_tsupport ℝ hn]

lemma dz_compact (hs : HasCompactSupport g) (a : Patch) : HasCompactSupport (dz a g) :=
  HasCompactSupport.of_support_subset_isCompact hs ((subset_tsupport _).trans (dz_tsupport g a))

lemma realD_dz (hg : ContDiff ℝ 2 g) (a b x : Patch) :
    realD a (dz b g) x = realD a (realD b g) x - I * realD a (realD (I • b) g) x := by
  have h (v : Patch) := (realD_smooth hg v).differentiable one_ne_zero x
  change fderiv ℝ (fun y => realD b g y - I * realD (I • b) g y) x a = _
  rw [fderiv_fun_sub (h b) ((h _).const_mul I),fderiv_const_mul (h _) I]
  rfl

lemma dz_dbar (hg : ContDiff ℝ 2 g) (a b : Patch) : dz a (dbar b g) = dbar b (dz a g) := by
  funext x
  change realD a (dbar b g) x - I * realD (I • a) (dbar b g) x =
    realD b (dz a g) x + I * realD (I • b) (dz a g) x
  simp only [realD_dbar hg,realD_dz hg]
  rw [realD_comm hg a b,realD_comm hg a (I • b),
    realD_comm hg (I • a) b,realD_comm hg (I • a) (I • b)]
  ring

theorem adjoint (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 2 f x) (hg : ContDiff ℝ 2 g)
    (hs : HasCompactSupport g) (a b : Patch) :
    (∫ x, hess f a b x * g x) = ∫ x, f x * hess g a b x := by
  have h₁ := dz_parts (fun x hx => dbar_cont (hf x hx) b)
    (hg.of_le (by simp)) hs a
  have h₂ := dbar_parts (fun x hx => (hf x (dz_tsupport g a hx)).of_le (by simp))
    (dz_smooth hg a) (dz_compact hs a) b
  unfold hess
  rw [dz_dbar hg,h₂,h₁,neg_neg]

lemma hess_cont {x : Patch} (hf : ContDiffAt ℝ 2 f x) (a b : Patch) :
    ContinuousAt (hess f a b) x := by
  have h := (dbar_cont hf b).continuousAt_fderiv one_ne_zero
  exact (h.clm_apply continuousAt_const).sub (continuousAt_const.mul (h.clm_apply continuousAt_const))

lemma hess_zero {x : Patch} (hx : x ∉ tsupport g) (a b : Patch) : hess g a b x = 0 := by
  have hh := fderiv_of_notMem_tsupport ℝ (fun h => hx (dbar_tsupport g b h))
  simp [hess,dz,hh]

end DMM.BT
