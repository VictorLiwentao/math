import DMM.AnalyticModuliDerivative
import Mathlib.Analysis.Complex.Liouville

/-! Pointwise proportional base-free homogeneous lifts of the same degree
differ by a single scalar. The ratio descends to the projective space,
hence is bounded on the punctured cone by compactness of its unit sphere.
Liouville's theorem on each affine line missing zero then gives constancy. -/
noncomputable section
namespace DMM
open Function Set Topology Filter

lemma constant_on_punctured_cone (c : ConeSpace → ℂ)
    (hc : ∀ v, v ≠ 0 → DifferentiableAt ℂ c v)
    (hs : ∀ (a : ℂ) v, a ≠ 0 → v ≠ 0 → c (a • v) = c v)
    {u v : ConeSpace} (hu : u ≠ 0) (hv : v ≠ 0) : c v = c u := by
  by_cases h : ∃ a : ℂ, v = a • u
  · obtain ⟨a,rfl⟩ := h
    exact hs a u (fun e => hv (by rw [e,zero_smul])) hu
  let l (z : ℂ) := (1-z) • u + z • v
  have hl : ∀ z, l z ≠ 0 := by
    intro z e
    apply h
    have hz : z ≠ 0 := by
      rintro rfl
      exact hu (by simpa [l] using e)
    refine ⟨z⁻¹ * -(1-z),?_⟩
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right (show (1-z) • u + z • v = 0 from e),
      inv_smul_smul₀ hz]
  have hd : Differentiable ℂ (c ∘ l) := by
    intro z
    apply (hc _ (hl z)).comp
    unfold l
    fun_prop
  have hc' : ContinuousOn c (Metric.sphere (0 : ConeSpace) 1) := by
    intro w hw
    apply (hc w ?_).continuousAt.continuousWithinAt
    rintro rfl
    simp at hw
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : ConeSpace) 1).exists_bound_of_continuousOn hc'
  have hb : Bornology.IsBounded (range (c ∘ l)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M,?_⟩
    rintro _ ⟨z,rfl⟩
    have ha : (↑‖l z‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hl z)))
    rw [comp_apply,← hs _ _ ha (hl z)]
    exact hM _ (by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm (hl z))
  simpa [l] using hd.apply_eq_apply_of_bounded hb 1 0

theorem constant_ratio {d : ℕ} (hd : 0 < d) {f g : ConeSpace → ConeSpace}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hn : ∀ v, v ≠ 0 → g v ≠ 0)
    (hc : ∀ v, v ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ f v = c • g v)
    (sf : ∀ (a : ℂ) v, f (a • v) = a ^ d • f v)
    (sg : ∀ (a : ℂ) v, g (a • v) = a ^ d • g v) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, f v = c • g v := by
  classical
  let c (v : ConeSpace) : ℂ := if h : v ≠ 0 then (hc v h).choose else 0
  have e : ∀ v, v ≠ 0 → c v ≠ 0 ∧ f v = c v • g v := by
    intro v hv
    unfold c
    rw [dite_eq_left hv]
    exact (hc v hv).choose_spec
  have dc : ∀ v, v ≠ 0 → DifferentiableAt ℂ c v := by
    intro v hv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn v hv)
    change g v i ≠ 0 at hi
    have dgi := differentiableAt_pi.mp (hg v) i
    apply ((differentiableAt_pi.mp (hf v) i).mul (dgi.inv hi)).congr_of_eventuallyEq
    filter_upwards [dgi.continuousAt.eventually_ne hi,continuousAt_id.eventually_ne hv] with w hw hw'
    change c w = f w i * (g w i)⁻¹
    rw [(e w hw').2, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have sc : ∀ (a : ℂ) v, a ≠ 0 → v ≠ 0 → c (a • v) = c v := by
    intro a v ha hv
    have hn' := smul_ne_zero ha hv
    apply (smul_left_inj (hn _ hn')).mp
    rw [← (e _ hn').2,sf,sg,(e _ hv).2,smul_comm]
  obtain ⟨u,hu⟩ := exists_ne (0 : ConeSpace)
  refine ⟨c u,(e u hu).1,fun v => ?_⟩
  by_cases hv : v = 0
  · have f0 : f 0 = 0 := by simpa [zero_pow hd.ne'] using sf 0 0
    have g0 : g 0 = 0 := by simpa [zero_pow hd.ne'] using sg 0 0
    rw [hv,f0,g0,smul_zero]
  rw [(e _ hv).2,constant_on_punctured_cone c dc sc hu hv]

end DMM
