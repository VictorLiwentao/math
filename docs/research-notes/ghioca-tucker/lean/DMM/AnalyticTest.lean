import DMM.AnalyticGauge
import DMM.AnalyticSquare

/-! The mixed integral now involves actual second derivatives of the
smooth stage, rather than externally supplied differential forms. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {z c u φ : Test} {x : Patch} {V : ℂ → ℂ}

/-- Coefficient of ddᶜu ∧ ddᶜφ up to a fixed nonzero scalar. -/
def wedgeHess (u φ : Test) (a b x : Patch) :=
  hess u a a x * hess φ b b x + hess u b b x * hess φ a a x -
  hess u a b x * hess φ b a x - hess u b a x * hess φ a b x

lemma wedge_chart (hc : ContDiffAt ℂ 2 c x) (hz : ContDiffAt ℂ 2 z x)
    (hV : ContDiff ℝ 2 V) (hr : ∀ w, conj (V w) = V w)
    (he : ∀ᶠ y in 𝓝 x, 5 * u y = ((c y).re:ℂ) + V (z y))
    (φ : Test) (a b : Patch) :
    wedgeHess u φ a b x = (((curvature V (z x)).re / 5:ℝ):ℂ) * wedge z φ a b x := by
  simp only [wedgeHess,hess_chart hc hz hV he,wedge,half,ofReal_div,ofReal_ofNat,
    conj_eq_iff_re.mp (curvature_real hV hr (z x))]
  unfold hess
  ring

lemma wedgeHess_support (hn : x ∉ tsupport φ) (u : Test) (a b : Patch) :
    wedgeHess u φ a b x = 0 := by
  have h (v : Patch) : fderiv ℝ (dbar v φ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hv => hn (dbar_tsupport φ v hv))
  simp [wedgeHess,hess,dz,h]

theorem actual_pair {U : Patch → ℝ} {G : ℂ → ℝ}
    (hz : ∀ x ∈ tsupport φ, ContDiffAt ℂ 2 z x)
    (hc : ∀ x ∈ tsupport φ, ContDiffAt ℂ 2 c x)
    (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (hr : ∀ x, conj (φ x) = φ x)
    (hG : Continuous G)
    (hu : ∀ x ∈ tsupport φ, 5 * U x = (c x).re + G (z x))
    (hV : ContDiff ℝ 2 V) (hR : ∀ w, conj (V w) = V w)
    (he : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, 5 * u y = ((c y).re:ℂ) + V (z y))
    (a b : Patch) :
    Integrable (fun x => (U x:ℂ) * wedgeHess u φ a b x) volume ∧
    (∫ x, (U x:ℂ) * wedgeHess u φ a b x) = 0 := by
  let W (w : ℂ) : ℝ := (curvature V w).re / 5
  have hw : Continuous W :=
    (continuous_re.comp (curvature_continuous hV)).div_const _
  have eq : (fun x => (U x:ℂ) * wedgeHess u φ a b x) =
      (fun x => (U x:ℂ) * (W (z x):ℂ) * wedge z φ a b x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [wedge_chart (hc x hx) (hz x hx) hV hR (he x hx),mul_assoc]
    · simp [wedge_support hx,wedgeHess_support hx]
  rw [eq]
  exact continuous_pair hz (fun x hx => (hc x hx).of_le (by simp)) hφ hs hr hw hG hu a b

end DMM.BT
