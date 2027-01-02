import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A C² function has nonnegative Laplacian at a local minimum, by
the one-dimensional second-derivative test on each real line. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology InnerProductSpace
open scoped Laplacian

lemma min_real_second {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) (hc : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! hn
  have hm := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    exact (hm.and h).mono fun _ ⟨a,b⟩ => le_antisymm a b
  rw [he.deriv.deriv_eq] at hn
  simp at hn

lemma min_direction {f : ℂ → ℝ} {z : ℂ} (h : IsLocalMin f z) (hc : ContDiffAt ℝ 2 f z)
    (v : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ f) z v v := by
  let L : ℝ → ℂ := fun t => z + t • v
  have he : L 0 = z := by simp [L]
  have dl (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have hl : Tendsto L (𝓝 0) (𝓝 z) := he ▸ (dl 0).continuousAt
  have mn : IsLocalMin (f ∘ L) 0 := by
    change ∀ᶠ y in 𝓝 0, f (L 0) ≤ f (L y)
    rw [he]
    exact hl.eventually h
  have d : deriv (f ∘ L) =ᶠ[𝓝 0] (fun y => fderiv ℝ f y v) ∘ L := by
    filter_upwards [hl.eventually (hc.eventually (by simp))] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y (dl y)).deriv
  have a := (hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have b := a.hasFDerivAt.clm_apply (hasFDerivAt_const v z (𝕜 := ℝ))
  have b' : HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) z).flip v) (L 0) := by
    rw [he]
    simpa using b
  have nn := min_real_second mn (hc.continuousAt.comp_of_eq (dl 0).continuousAt he)
  rw [d.deriv_eq,(b'.comp_hasDerivAt 0 (dl 0)).deriv] at nn
  exact nn

lemma min_laplacian {f : ℂ → ℝ} {z : ℂ} (h : IsLocalMin f z) (hc : ContDiffAt ℝ 2 f z) :
    0 ≤ Δ f z := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  exact add_nonneg (min_direction h hc 1) (min_direction h hc I)

end DMM.BT
