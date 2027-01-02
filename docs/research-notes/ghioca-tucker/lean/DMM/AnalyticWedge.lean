import DMM.AnalyticRow

/-! Distributional testing of a continuous density pulled back from one
complex variable. The formula uses the mixed (2,2) coefficient of the
pullback and ∂∂̄φ. The scalar normalization is immaterial for vanishing. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {z c φ : Test} {W : ℂ → ℂ}

lemma dbar_smooth (hφ : ContDiff ℝ 2 φ) (a : Patch) : ContDiff ℝ 1 (dbar a φ) :=
  let h := hφ.fderiv_right (m := 1) (by exact le_rfl)
  (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))

lemma dbar_tsupport (φ : Test) (a : Patch) : tsupport (dbar a φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  simp [dbar,fderiv_of_notMem_tsupport ℝ hn]

lemma dbar_compact (hs : HasCompactSupport φ) (a : Patch) : HasCompactSupport (dbar a φ) :=
  HasCompactSupport.of_support_subset_isCompact hs
    ((subset_tsupport _).trans (dbar_tsupport φ a))

def half (z φ : Test) (a b x : Patch) : ℂ :=
  grad z a x * conj (grad z a x) * dz b (dbar b φ) x -
  grad z b x * conj (grad z a x) * dz a (dbar b φ) x

def wedge (z φ : Test) (a b x : Patch) := half z φ a b x + half z φ b a x

variable (hz : ∀ x ∈ tsupport φ, ContDiffAt ℂ 2 z x)
  (hc : ∀ x ∈ tsupport φ, ContDiffAt ℂ 1 c x)
  (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ)
include hz hc hφ hs

lemma anti_half (hW : Continuous W) (a b : Patch) :
    Integrable (fun x => W (z x) * conj (c x) * half z φ a b x) volume ∧
    (∫ x, W (z x) * conj (c x) * half z φ a b x) = 0 := by
  let r := c * grad z a
  have hr : ∀ x ∈ tsupport (dbar b φ), ContDiffAt ℂ 1 r x := fun x hx =>
    (hc x (dbar_tsupport φ b hx)).mul (grad_smooth (hz x (dbar_tsupport φ b hx)) a)
  have h' : ∀ x ∈ tsupport (dbar b φ), ContDiffAt ℂ 2 z x :=
    fun x hx => hz x (dbar_tsupport φ b hx)
  have eq : (fun x => W (z x) * conj (c x) * half z φ a b x) =
      (fun x => row z r W a b (dbar b φ) x - row z r W b a (dbar b φ) x) := by
    funext x
    simp only [half,row,flux,r,Pi.mul_apply,comp_apply,conjCLE_apply,map_mul]
    ring
  have hi := row_int h' hr (dbar_smooth hφ b) (dbar_compact hs b) hW
  rw [eq]
  refine ⟨(hi a b).sub (hi b a),?_⟩
  rw [integral_sub (hi a b) (hi b a),
    row_comm h' hr (dbar_smooth hφ b) (dbar_compact hs b) hW a b,sub_self]

theorem anti_wedge (hW : Continuous W) (a b : Patch) :
    Integrable (fun x => W (z x) * conj (c x) * wedge z φ a b x) volume ∧
    (∫ x, W (z x) * conj (c x) * wedge z φ a b x) = 0 := by
  obtain ⟨hi,ei⟩ := anti_half hz hc hφ hs hW a b
  obtain ⟨hj,ej⟩ := anti_half hz hc hφ hs hW b a
  simp only [wedge,mul_add]
  exact ⟨hi.add hj,by rw [integral_add hi hj,ei,ej,zero_add]⟩
end DMM.BT
