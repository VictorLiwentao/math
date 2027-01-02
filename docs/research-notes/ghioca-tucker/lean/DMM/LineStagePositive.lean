import DMM.LineStage
import DMM.LineMin
import DMM.AnalyticHessian
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Curvature of finite-stage potentials on the conic. At every point,
a norming complex functional gives a scalar harmonic minorant touching
the vector log norm. The ordinary Laplacian test gives positivity. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology InnerProductSpace
open scoped Laplacian

theorem curvature_laplacian {V : ℂ → ℂ} (hV : ContDiff ℝ 2 V) (w : ℂ) :
    curvature V w = Δ V w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ V) w :=
    (hV.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero w
  have hx (a : ℂ) : DifferentiableAt ℝ (fun z => fderiv ℝ V z a) w :=
    hd.clm_apply (differentiableAt_const a)
  have e (a : ℂ) : fderiv ℝ (barLine V) w a =
      fderiv ℝ (fderiv ℝ V) w a 1 + I * fderiv ℝ (fderiv ℝ V) w a I := by
    change fderiv ℝ (fun z => fderiv ℝ V z 1 + I * fderiv ℝ V z I) w a = _
    rw [fderiv_fun_add (hx 1) ((hx _).const_mul I),fderiv_const_mul (hx _) I,
      fderiv_clm_apply hd (differentiableAt_const 1),
      fderiv_clm_apply hd (differentiableAt_const I)]
    simp
  simp only [curvature,e,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [(hV.contDiffAt.isSymmSndFDerivAt (x:=w) (by simp)).eq 1 I]
  linear_combination -fderiv ℝ (fderiv ℝ V) w I I * I_mul_I

theorem log_norm_subharmonic {v : ℂ → V4} (hv : Differentiable ℂ v) {w : ℂ}
    (hn : v w ≠ 0) {c : ℝ} (hc : 0 ≤ c) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (he : ∀ z, u z = c * Real.log ‖v z‖) : 0 ≤ Δ u w := by
  obtain ⟨L,hL,hLw⟩ := exists_dual_vector ℂ (v w) (norm_ne_zero_iff.mpr hn)
  let g : ℂ → ℂ := L ∘ v
  have hd : Differentiable ℂ g := L.differentiable.comp hv
  have hg : g w = (‖v w‖ : ℂ) := hLw
  have hn' : g w ≠ 0 := by simpa only [hg,ofReal_ne_zero,norm_ne_zero_iff] using hn
  let h : ℂ → ℝ := fun z => c * Real.log ‖g z‖
  have hh : HarmonicAt h w := ((hd.analyticAt w).harmonicAt_log_norm hn').const_smul
  have hw : (u - h) w = 0 := by
    simp only [Pi.sub_apply,h,he,hg,norm_real,Real.norm_of_nonneg (norm_nonneg _),sub_self]
  have hm : IsLocalMin (u-h) w := by
    filter_upwards [hd.continuous.continuousAt.eventually_ne hn'] with z hz
    rw [hw,Pi.sub_apply,sub_nonneg,he]
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.log_le_log (norm_pos_iff.mpr hz)
    simpa only [g,comp_apply,hL,one_mul] using L.le_opNorm (v z)
  have hnn := min_laplacian hm (hu.contDiffAt.sub hh.1)
  rw [hu.contDiffAt.laplacian_sub hh.1,hh.2.eq_of_nhds,Pi.zero_apply,sub_zero] at hnn
  exact hnn

theorem lineStage_nonneg (j : Side) (n : ℕ) (w : ℂ) :
    0 ≤ (curvature (Complex.ofReal ∘ lineStage j n) w).re := by
  have hd : Differentiable ℂ (fun z => (dyn 0)^[n] (toLift (param j z))) := by
    simp only [dyn_toLift_iter]
    apply (differentiable_piLp 2).mpr
    intro i z
    exact vector_diff (poly_iter_diff (t := fun _ => 0) (differentiableAt_const 0) (param_diff j z) n) i
  have hn := dyn_iter (basefree_zero ℂ) _ (param_ne j w) n
  have hu := lineStage_smooth j n
  change 0 ≤ (curvature (ofRealCLM ∘ lineStage j n) w).re
  rw [curvature_laplacian (ofRealCLM.contDiff.comp hu),hu.contDiffAt.laplacian_CLM_comp_left]
  exact log_norm_subharmonic hd hn (show 0 ≤ (1/5:ℝ)^n by positivity) hu (fun _ => rfl)

end DMM.BT
