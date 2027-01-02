import DMM.AnalyticCriterion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A disk witnessing a nonzero first power also gives a test on
the same type of two-dimensional parameter domain as the square.
The pullback is allowed to be constant in the second variable. -/
noncomputable section
namespace DMM.BT
open Complex Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian

lemma disk_product {s u : ℂ} {p : ℂ → Point ℂ}
    (h : ∀ᶠ z in 𝓝 u, DiffLift p z ∧ vector (p z) ≠ 0 ∧ onCurve s (p z)) :
    ContDiffAt ℂ 2 (fun x : Patch => vector (p x.1)) (u,0) ∧
    vector (p u) ≠ 0 ∧ ∀ᶠ x : Patch in 𝓝 (u,0), onCurve s (p x.1) := by
  have a : ContDiffAt ℂ 2 (fun z => vector (p z)) u := by
    apply contDiffAt_pi.mpr
    intro i
    suffices hi : ∀ᶠ z in 𝓝 u, DifferentiableAt ℂ (fun y => vector (p y) i) z from
      (Complex.analyticAt_iff_eventually_differentiableAt.mpr hi).contDiffAt
    filter_upwards [h] with z hz
    fin_cases i
    · exact hz.1.1
    · exact hz.1.2.1
    · exact hz.1.2.2.1
    · exact hz.1.2.2.2
  exact ⟨a.comp (u,0) contDiffAt_fst,h.self_of_nhds.2.1,
    (continuous_fst.tendsto (u,0)).eventually (h.mono fun _ hz => hz.2.2)⟩

lemma product_pairing {G : ℂ → ℝ} {f g : ℂ → ℝ} {ψ : Test}
    (e : ∀ x, hess ψ firstVec firstVec x = ((Δ f x.1 * g x.2 : ℝ) : ℂ))
    (hn : (∫ z, G z * Δ f z) ≠ 0) (hg : 0 < ∫ z, g z) :
    (∫ x : Patch, (G x.1 : ℂ) * hess ψ firstVec firstVec x) ≠ 0 := by
  have he (x : Patch) : (G x.1 : ℂ) * hess ψ firstVec firstVec x =
      ((G x.1 * Δ f x.1) * g x.2 : ℝ) := by
    simp only [e,mul_assoc,ofReal_mul]
  simp_rw [he]
  rw [integral_complex_ofReal,ofReal_ne_zero]
  exact (integral_prod_mul (μ := volume) (ν := volume) (fun z => G z * Δ f z) g).trans_ne
    (mul_ne_zero hn hg.ne')

lemma second_bump {W : Set ℂ} (hw : W ∈ 𝓝 (0 : ℂ)) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      0 < ∫ z, g z := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw
  let g : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨g,g.contDiff,g.hasCompactSupport,by rw [g.tsupport_eq]; exact h,g.integral_pos⟩

end DMM.BT
