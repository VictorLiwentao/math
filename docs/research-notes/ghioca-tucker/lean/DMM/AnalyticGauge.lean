import DMM.AnalyticHessian

/-! The change of homogeneous lift contributes the real part of a
holomorphic logarithm. Its complex Hessian vanishes, even when it
depends on both variables of the patch. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology
open scoped ContDiff ComplexConjugate
variable {z c f g u : Test} {x : Patch} {V : ℂ → ℂ}

def rp := Complex.ofRealCLM.comp Complex.reCLM

lemma dbar_re (hc : DifferentiableAt ℂ c x) (b : Patch) :
    dbar b (rp ∘ c) x = conj (grad c b x) := by
  have e := (rp.hasFDerivAt.comp x (hc.hasFDerivAt.restrictScalars ℝ)).fderiv
  simp only [dbar,e,ContinuousLinearMap.comp_apply,real_apply,map_smul,smul_eq_mul]
  change ((fderiv ℂ c x b).re:ℂ) + I * ((I * fderiv ℂ c x b).re:ℂ) = conj (fderiv ℂ c x b)
  rw [I_mul_re,ofReal_neg]
  have h := congrArg (starRingEnd ℂ) (re_add_im (fderiv ℂ c x b))
  simp only [map_add,map_mul,conj_ofReal,conj_I] at h
  linear_combination h

lemma dbar_scaled (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (k : ℂ) (b : Patch) :
    dbar b (fun y => k * (f y + g y)) x = k * (dbar b f x + dbar b g x) := by
  simp only [dbar,fderiv_const_mul (hf.fun_add hg) k,fderiv_fun_add hf hg,add_apply,
    smul_apply,smul_eq_mul]
  ring

lemma dz_scaled (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (k : ℂ) (b : Patch) :
    dz b (fun y => k * (f y + g y)) x = k * (dz b f x + dz b g x) := by
  simp only [dz,fderiv_const_mul (hf.fun_add hg) k,fderiv_fun_add hf hg,add_apply,
    smul_apply,smul_eq_mul]
  ring

lemma dbar_cont (hg : ContDiffAt ℝ 2 g x) (b : Patch) : ContDiffAt ℝ 1 (dbar b g) x :=
  let h := hg.fderiv_right (m := 1) (by exact le_rfl)
  (h.clm_apply contDiffAt_const).add (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

lemma hess_gauge (hc : ContDiffAt ℂ 2 c x) (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, 5 * u y = ((c y).re:ℂ) + g y) (a b : Patch) :
    hess u a b x = (5:ℂ)⁻¹ * hess g a b x := by
  have h : u =ᶠ[𝓝 x] fun y => (5:ℂ)⁻¹ * (rp (c y) + g y) := by
    filter_upwards [he] with y hy
    change u y = (5:ℂ)⁻¹ * (((c y).re:ℂ) + g y)
    rw [← hy,inv_mul_cancel_left₀ (by norm_num : (5:ℂ) ≠ 0)]
  have e : dbar b u =ᶠ[𝓝 x] fun y => (5:ℂ)⁻¹ * ((conjCLE ∘ grad c b) y + dbar b g y) := by
    filter_upwards [h.eventuallyEq_nhds,hc.eventually (by simp),hg.eventually (by simp)] with y hy dc dg
    have dc' := dc.differentiableAt (by simp)
    have dr := rp.differentiableAt.comp y (dc'.restrictScalars ℝ)
    have eq : dbar b u y = dbar b (fun w => (5:ℂ)⁻¹ * ((rp ∘ c) w + g w)) y := by
      unfold dbar
      rw [hy.fderiv_eq]
      rfl
    rw [eq,dbar_scaled dr (dg.differentiableAt (by simp)),dbar_re dc']
    rfl
  have dc := (grad_smooth hc b).differentiableAt one_ne_zero
  have dr := conjCLE.differentiableAt.comp x (dc.restrictScalars ℝ)
  rw [hess,dz_congr e,dz_scaled dr ((dbar_cont hg b).differentiableAt one_ne_zero),
    dz_anti dc,zero_add]
  rfl

theorem hess_chart (hc : ContDiffAt ℂ 2 c x) (hz : ContDiffAt ℂ 2 z x)
    (hV : ContDiff ℝ 2 V) (he : ∀ᶠ y in 𝓝 x, 5 * u y = ((c y).re:ℂ) + V (z y))
    (a b : Patch) :
    hess u a b x = (5:ℂ)⁻¹ * (grad z a x * conj (grad z b x) * curvature V (z x)) := by
  rw [hess_gauge hc (hV.contDiffAt.comp x (hz.restrict_scalars ℝ)) he,hess_comp hz hV]

end DMM.BT
