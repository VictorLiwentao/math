import DMM.Family
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! Chartwise complex rank and the weak-limit passage for the square.
An analytic application requires charts, the metric coefficients and
convergence to the Bedford--Taylor product. Those inputs are explicit. -/
namespace DMM
noncomputable section
open Filter MeasureTheory
open scoped Topology
abbrev Patch := ℂ × ℂ
abbrev Ambient := Fin 3 → ℂ

def firstVec : Patch := (1,0)
def secondVec : Patch := (0,1)

/-- The determinant giving the coefficient of the pulled-back square,
up to the choice of a volume normalization. -/
def density (h : Ambient → Ambient → ℂ) (D : Patch →L[ℂ] Ambient) : ℂ :=
  h (D firstVec) (D firstVec) * h (D secondVec) (D secondVec) -
  h (D firstVec) (D secondVec) * h (D secondVec) (D firstVec)

def weightLaw (h : Ambient → Ambient → ℂ) : Prop :=
  ∀ (a b : ℂ) (v : Ambient), h (a • v) (b • v) = a * star b * h v v

lemma line_square_zero (h : Ambient → Ambient → ℂ) (hh : weightLaw h)
    (α : Patch →L[ℂ] ℂ) (β : ℂ →L[ℂ] Ambient) :
    density h (β.comp α) = 0 := by
  have e (x : Patch) : β.comp α x = α x • β 1 := by
    change β (α x) = _
    rw [← map_smul,smul_eq_mul,mul_one]
  unfold density
  rw [e,e,hh,hh,hh,hh]
  ring

/-- Local holomorphic factorization through a one-dimensional chart. -/
def curveChart (G : Patch → Ambient) (x : Patch) : Prop :=
  ∃ (a : Patch → ℂ) (b : ℂ → Ambient) (α : Patch →L[ℂ] ℂ) (β : ℂ →L[ℂ] Ambient),
    HasFDerivAt a α x ∧ HasFDerivAt b β (a x) ∧ b ∘ a =ᶠ[𝓝 x] G

theorem patch_square_zero {G : Patch → Ambient} {x : Patch} (hc : curveChart G x)
    {h : Ambient → Ambient → ℂ} (hh : weightLaw h) :
    density h (fderiv ℂ G x) = 0 := by
  obtain ⟨a,b,α,β,ha,hb,e⟩ := hc
  have eq : HasFDerivAt G (β.comp α) x := (hb.comp x ha).congr_of_eventuallyEq e.symm
  rw [eq.fderiv]
  exact line_square_zero h hh α β

/-- Test-integral form. A weight can include the test function, a cutoff,
and any normalization. Charts may depend on the iterate and test point. -/
theorem weak_square_zero (μ : Measure Patch) (G : ℕ → Patch → Ambient)
    (h : ℕ → Patch → Ambient → Ambient → ℂ) (w : ℕ → Patch → ℂ)
    (localData : ∀ n x, w n x ≠ 0 → curveChart (G n) x ∧ weightLaw (h n x))
    (v : ℂ)
    (limit : Tendsto (fun n => ∫ x, w n x * density (h n x) (fderiv ℂ (G n) x) ∂μ)
      atTop (𝓝 v)) : v = 0 := by
  apply tendsto_nhds_unique limit
  apply (tendsto_const_nhds (x := (0:ℂ))).congr'
  filter_upwards with n
  have zero (x : Patch) : w n x * density (h n x) (fderiv ℂ (G n) x) = 0 := by
    by_cases hw : w n x = 0
    · rw [hw,zero_mul]
    obtain ⟨hc,hh⟩ := localData n x hw
    rw [patch_square_zero hc hh,mul_zero]
  simp only [zero,integral_zero]

/-- For a nonzero compactly supported base test of positive integral, the
fiber masses 40 give a nonzero pairing. Convergence and the finite-stage
fiber integrals are hypotheses. -/
theorem first_pairing {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (φ : I → ℝ) (hp : 0 < ∫ x, φ x ∂μ)
    (mass : ℕ → I → ℝ) (hm : ∀ n x, mass n x = 40)
    (v : ℝ) (limit : Tendsto (fun n => ∫ x, φ x * mass n x ∂μ) atTop (𝓝 v)) :
    0 < v := by
  have e : v = (∫ x, φ x ∂μ) * 40 := by
    apply tendsto_nhds_unique limit
    simp only [hm,integral_mul_const]
    exact tendsto_const_nhds
  rw [e]
  positivity

end
end DMM
