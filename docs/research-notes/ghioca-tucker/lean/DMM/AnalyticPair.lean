import DMM.AnalyticHermitian
import DMM.AnalyticWedge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Allow the original potential in the test, including its
pluriharmonic change of gauge. A real test has a Hermitian complex
Hessian, so the conjugate of the antiholomorphic identity supplies
the holomorphic half as well. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {z c φ : Test} {W : ℂ → ℝ}

lemma wedge_real (hφ : ContDiff ℝ 2 φ) (hr : ∀ x, conj (φ x) = φ x) (z : Test)
    (a b x : Patch) : conj (wedge z φ a b x) = wedge z φ a b x := by
  simp only [wedge,half,map_add,map_sub,map_mul,starRingEnd_self_apply,hermitian hφ hr]
  ring

lemma real_wedge (hz : ∀ x ∈ tsupport φ, ContDiffAt ℂ 2 z x)
    (hc : ∀ x ∈ tsupport φ, ContDiffAt ℂ 1 c x)
    (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (hr : ∀ x, conj (φ x) = φ x)
    (hW : Continuous W) (a b : Patch) :
    Integrable (fun x => (W (z x):ℂ) * ((c x).re:ℂ) * wedge z φ a b x) volume ∧
    (∫ x, (W (z x):ℂ) * ((c x).re:ℂ) * wedge z φ a b x) = 0 := by
  let F (x : Patch) := (W (z x):ℂ) * conj (c x) * wedge z φ a b x
  have h : Integrable F volume ∧ (∫ x, F x) = 0 :=
    anti_wedge hz hc hφ hs (continuous_ofReal.comp hW) a b
  have hj : Integrable (fun x => conj (F x)) volume :=
    conjCLE.toContinuousLinearMap.integrable_comp h.1
  have e : (fun x => (W (z x):ℂ) * ((c x).re:ℂ) * wedge z φ a b x) =
      (fun x => (2:ℂ)⁻¹ * (F x + conj (F x))) := by
    funext x
    simp only [F,map_mul,starRingEnd_self_apply,conj_ofReal,wedge_real hφ hr]
    have ht : c x + conj (c x) = 2 * ((c x).re:ℂ) := by rw [add_conj,ofReal_mul,ofReal_ofNat]
    linear_combination -(W (z x):ℂ) * wedge z φ a b x / 2 * ht
  rw [e]
  refine ⟨(h.1.add hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_add h.1 hj,integral_conj,h.2,map_zero,zero_add,mul_zero]

lemma wedge_support {x : Patch} (hn : x ∉ tsupport φ) (z : Test) (a b : Patch) :
    wedge z φ a b x = 0 := by
  have h (v : Patch) : fderiv ℝ (dbar v φ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hv => hn (dbar_tsupport φ v hv))
  simp [wedge,half,dz,h]

theorem continuous_pair (hz : ∀ x ∈ tsupport φ, ContDiffAt ℂ 2 z x)
    (hc : ∀ x ∈ tsupport φ, ContDiffAt ℂ 1 c x)
    (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (hr : ∀ x, conj (φ x) = φ x)
    (hW : Continuous W) {V : ℂ → ℝ} (hV : Continuous V)
    {U : Patch → ℝ} (hu : ∀ x ∈ tsupport φ, 5 * U x = (c x).re + V (z x))
    (a b : Patch) :
    Integrable (fun x => (U x:ℂ) * (W (z x):ℂ) * wedge z φ a b x) volume ∧
    (∫ x, (U x:ℂ) * (W (z x):ℂ) * wedge z φ a b x) = 0 := by
  obtain ⟨hi,ei⟩ := real_wedge hz hc hφ hs hr hW a b
  have c1 : ∀ x ∈ tsupport φ, ContDiffAt ℂ 1 (fun _ => (1:ℂ)) x := fun _ _ => contDiffAt_const
  obtain ⟨hj,ej⟩ := real_wedge hz c1 hφ hs hr (hW.mul hV) a b
  simp only [Pi.mul_apply,one_re,ofReal_one,mul_one,ofReal_mul] at hj ej
  have e : (fun x => (U x:ℂ) * (W (z x):ℂ) * wedge z φ a b x) =
      (fun x => (5:ℂ)⁻¹ * ((W (z x):ℂ) * ((c x).re:ℂ) * wedge z φ a b x +
        (W (z x):ℂ) * (V (z x):ℂ) * wedge z φ a b x)) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have h := congrArg Complex.ofReal (hu x hx)
      simp only [ofReal_mul,ofReal_add,ofReal_ofNat] at h
      linear_combination (W (z x):ℂ) * wedge z φ a b x / 5 * h
    · simp [wedge_support hx]
  rw [e]
  refine ⟨(hi.add hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hi hj,ei,ej,zero_add,mul_zero]

end DMM.BT
