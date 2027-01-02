import DMM.AnalyticBedford
import DMM.AnalyticFirst
import DMM.LineStagePositive

/-! Compact product tests on a two-dimensional holomorphic patch.
The two Wirtinger derivatives in the first direction multiply to the
ordinary Laplacian in that variable, leaving the other factor intact. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology InnerProductSpace Set
open scoped ContDiff Laplacian

def tensorBump (f g : ℂ → ℝ) (x : Patch) : ℂ := ((f x.1 * g x.2 : ℝ) : ℂ)

variable {f g : ℂ → ℝ}

theorem tensor_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (tensorBump f g) :=
  ofRealCLM.contDiff.comp ((hf.comp contDiff_fst).mul (hg.comp contDiff_snd))

theorem tensor_support (f g : ℂ → ℝ) :
    tsupport (tensorBump f g) ⊆ tsupport f ×ˢ tsupport g := by
  apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport g))
  intro x hx
  have h : f x.1 * g x.2 ≠ 0 := by
    intro h
    exact hx (by simp [tensorBump,h])
  exact ⟨subset_tsupport f (mul_ne_zero_iff.mp h).1,
    subset_tsupport g (mul_ne_zero_iff.mp h).2⟩

theorem tensor_compact (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (tensorBump f g) :=
  HasCompactSupport.of_support_subset_isCompact (hf.prod hg)
    ((subset_tsupport _).trans (tensor_support f g))

lemma tensor_dbar_product {u v : Test} {x : Patch}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dbar firstVec (u*v) x = dbar firstVec u x * v x + u x * dbar firstVec v x := by
  simp only [dbar,fderiv_mul hu hv,add_apply,smul_apply,smul_eq_mul]
  ring

lemma tensor_first (x : Patch) : grad Prod.fst firstVec x = 1 := by
  change fderiv ℂ (⇑(ContinuousLinearMap.fst ℂ ℂ ℂ)) x firstVec = 1
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma tensor_second (x : Patch) : grad Prod.snd firstVec x = 0 := by
  change fderiv ℂ (⇑(ContinuousLinearMap.snd ℂ ℂ ℂ)) x firstVec = 0
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem tensor_hess (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Patch) :
    hess (tensorBump f g) firstVec firstVec x = ((Δ f x.1 * g x.2 : ℝ) : ℂ) := by
  let u : Test := (ofRealCLM ∘ f) ∘ Prod.fst
  let v : Test := (ofRealCLM ∘ g) ∘ Prod.snd
  have hf' : ContDiff ℝ 2 (ofRealCLM ∘ f) := ofRealCLM.contDiff.comp (hf.of_le (by simp))
  have hg' : ContDiff ℝ 2 (ofRealCLM ∘ g) := ofRealCLM.contDiff.comp (hg.of_le (by simp))
  have hu : ContDiff ℝ 2 u := hf'.comp contDiff_fst
  have hv : ContDiff ℝ 2 v := hg'.comp contDiff_snd
  have hπ : ContDiff ℂ 2 (Prod.fst : Test) := contDiff_fst
  have hρ : Differentiable ℂ (Prod.snd : Test) := differentiable_snd
  have e : tensorBump f g = u * v := by
    funext y
    rw [tensorBump,ofReal_mul]
    rfl
  have e' : dbar firstVec (u*v) = dbar firstVec u * v := by
    funext y
    have hz : dbar firstVec v y = 0 := by
      rw [show v = (ofRealCLM ∘ g) ∘ Prod.snd from rfl,
        dbar_comp (hρ y) (hg'.differentiable (by simp) _) firstVec, tensor_second,map_zero,zero_mul]
    rw [tensor_dbar_product (hu.differentiable (by simp) _) (hv.differentiable (by simp) _),
      hz,mul_zero,add_zero]
    rfl
  have hz : dz firstVec v x = 0 := by
    rw [show v = (ofRealCLM ∘ g) ∘ Prod.snd from rfl,
      dz_comp (hρ x) (hg'.differentiable (by simp) _) firstVec,tensor_second,zero_mul]
  have hh : hess u firstVec firstVec x = ((Δ f x.1 : ℝ) : ℂ) := by
    rw [show u = (ofRealCLM ∘ f) ∘ Prod.fst from rfl,
      hess_comp (hπ.contDiffAt (x:=x)) hf',tensor_first,map_one,one_mul,one_mul,
      curvature_laplacian hf', (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.laplacian_CLM_comp_left]
    rfl
  rw [e,hess,e',dz_mul ((dbar_smooth hu firstVec).differentiable one_ne_zero _)
    (hv.differentiable (by simp) _),hz,mul_zero,add_zero,← hess,hh,ofReal_mul]
  rfl

end DMM.BT
