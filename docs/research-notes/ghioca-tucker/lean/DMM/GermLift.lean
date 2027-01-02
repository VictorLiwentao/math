import DMM.GermFinite
import DMM.GermRational

/-! A finite extension of the rational function field inside ℂ admits
a holomorphic branch at the chosen transcendental centre. -/
namespace DMM
open Filter Topology IntermediateField

theorem algebraic_germ_lift (K : Type*) [Field K] [Algebra K ℂ]
    (u : ℂ) (hu : Transcendental K u)
    (L : IntermediateField K⟮u⟯ ℂ) [FiniteDimensional K⟮u⟯ L] :
    ∃ ι : L →+* Germ (𝓝 u) ℂ, (∀ a, germAt u (ι a) = (a : ℂ)) ∧
      (∀ a, ∃ f : ℂ → ℂ, (↑f : Germ (𝓝 u) ℂ) = ι a ∧ AnalyticAt ℂ f u) ∧
      ι (algebraMap K⟮u⟯ L (AdjoinSimple.gen K u)) = (↑(id : ℂ → ℂ) : Germ (𝓝 u) ℂ) ∧
      ∀ c : K, ι (algebraMap K L c) = ↑(fun _ : ℂ => algebraMap K ℂ c) := by
  obtain ⟨j,hj,hx,hc⟩ := rational_germ_lift K u hu
  obtain ⟨k,hk,he⟩ := finite_germ_lift j hj L
  refine ⟨(holGerm u).subtype.comp k, hk, fun a => (k a).2, ?_, ?_⟩
  · rw [RingHom.comp_apply,he,hx]
    rfl
  · intro c
    rw [RingHom.comp_apply,IsScalarTower.algebraMap_apply K K⟮u⟯ L,he,hc]
    rfl
end DMM
