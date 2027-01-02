import DMM.AnalyticHermitian

/-! Chain rule for the mixed complex Hessian along a scalar holomorphic
map. The factors below include the conventional factor of four, as each
Wirtinger derivative is doubled in this development. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology
open scoped ContDiff ComplexConjugate
variable {z : Test} {x : Patch} {V : ℂ → ℂ}

def barLine (V : ℂ → ℂ) (w : ℂ) := fderiv ℝ V w 1 + I * fderiv ℝ V w I

def curvature (V : ℂ → ℂ) (w : ℂ) :=
  fderiv ℝ (barLine V) w 1 - I * fderiv ℝ (barLine V) w I

def hess (f : Test) (a b x : Patch) := dz a (dbar b f) x

lemma dbar_real_linear (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a + I * L (I*a) = conj a * (L 1 + I * L I) := by
  have e (w : ℂ) : L w = (w.re:ℂ)*L 1 + (w.im:ℂ)*L I := by
    rw [← Complex.real_smul,← Complex.real_smul,← map_smul,← map_smul,← map_add]
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  rw [e a,e (I*a),I_mul_re,I_mul_im,ofReal_neg]
  have h := congrArg (starRingEnd ℂ) (re_add_im a)
  simp only [map_add,map_mul,conj_ofReal,conj_I] at h
  linear_combination (L 1 + I * L I) * h + (a.im:ℂ) * L I * I_mul_I

lemma dbar_comp (hz : DifferentiableAt ℂ z x) (hV : DifferentiableAt ℝ V (z x)) (b : Patch) :
    dbar b (V ∘ z) x = conj (grad z b x) * barLine V (z x) := by
  simp only [dbar,grad,fderiv_comp x hV (hz.restrictScalars ℝ),hz.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.comp_apply,real_apply,map_smul,smul_eq_mul]
  exact dbar_real_linear _ _

lemma barLine_smooth (hV : ContDiff ℝ 2 V) : ContDiff ℝ 1 (barLine V) :=
  let h := hV.fderiv_right (m := 1) (by exact le_rfl)
  (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

lemma curvature_continuous (hV : ContDiff ℝ 2 V) : Continuous (curvature V) :=
  let h := (barLine_smooth hV).continuous_fderiv one_ne_zero
  (h.clm_apply continuous_const).sub (continuous_const.mul (h.clm_apply continuous_const))

lemma dz_congr {f g : Test} (h : f =ᶠ[𝓝 x] g) (a : Patch) : dz a f x = dz a g x := by
  unfold dz
  rw [h.fderiv_eq]

theorem hess_comp (hz : ContDiffAt ℂ 2 z x) (hV : ContDiff ℝ 2 V) (a b : Patch) :
    hess (V ∘ z) a b x = grad z a x * conj (grad z b x) * curvature V (z x) := by
  have e : dbar b (V ∘ z) =ᶠ[𝓝 x] (conjCLE ∘ grad z b) * (barLine V ∘ z) := by
    filter_upwards [hz.eventually (by simp)] with y hy
    exact dbar_comp (hy.differentiableAt (by simp)) (hV.differentiable (by simp) _) b
  have l := (grad_smooth hz b).differentiableAt one_ne_zero
  have d := hz.differentiableAt (by simp)
  have h := (barLine_smooth hV).differentiable one_ne_zero (z x)
  have hd := conjCLE.differentiableAt.comp x (l.restrictScalars ℝ)
  rw [hess,dz_congr e,dz_mul hd (h.comp x (d.restrictScalars ℝ)),dz_anti l,dz_comp d h]
  simp only [zero_mul,zero_add,comp_apply,conjCLE_apply,curvature]
  ring

lemma curvature_real (hV : ContDiff ℝ 2 V) (hr : ∀ w, conj (V w) = V w) (w : ℂ) :
    conj (curvature V w) = curvature V w := by
  let π : Test := Prod.fst
  have hπ : ContDiff ℂ 2 π := contDiff_fst
  have h : ContDiff ℝ 2 (V ∘ π) := hV.comp contDiff_fst
  have e : hess (V ∘ π) firstVec firstVec (w,0) = curvature V w := by
    rw [hess_comp hπ.contDiffAt hV]
    have g : grad π firstVec (w,0) = 1 := by
      change fderiv ℂ (⇑(ContinuousLinearMap.fst ℂ ℂ ℂ)) (w,0) firstVec = 1
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [g,map_one,one_mul,one_mul]
  rw [← e]
  exact hermitian h (fun x => hr _) _ _ _

end DMM.BT
