import DMM.GermRing
import DMM.AnalyticRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect

/-! A chosen complex embedding of a finite field extension lifts along a
holomorphic deformation of its base embedding. Separability ensures that
the chosen primitive element is a simple root at the centre. -/
namespace DMM
open Filter Topology Polynomial
variable {A : Type*} [Field A] [Algebra A ℂ] {u : ℂ}

lemma simple_germ_lift (j : A →+* holGerm u)
    (hj : ∀ a, holAt u (j a) = algebraMap A ℂ a)
    (p : A[X]) (z : ℂ) (h : p.Separable) (hz : aeval z p = 0) :
    ∃ g : holGerm u, holAt u g = z ∧ eval₂ j g p = 0 := by
  let k := (holGerm u).subtype.comp j
  have ek : (germAt u).comp k = algebraMap A ℂ := RingHom.ext hj
  have ha (i : ℕ) : ∃ f : ℂ → ℂ, (↑f : Germ (𝓝 u) ℂ) = (p.map k).coeff i ∧ AnalyticAt ℂ f u := by
    rw [coeff_map]
    exact (j (p.coeff i)).2
  have he : ((p.map k).map (germAt u)).eval z = 0 := by
    rw [Polynomial.map_map,ek,eval_map,← aeval_def,hz]
  have hd : ((p.map k).map (germAt u)).derivative.eval z ≠ 0 := by
    rw [Polynomial.map_map,ek,derivative_map,eval_map,← aeval_def]
    exact h.aeval_derivative_ne_zero hz
  obtain ⟨f,hf,heq,h0⟩ := analytic_germ_root u z _ ha he hd
  let g : holGerm u := ⟨↑f, f, rfl, hf⟩
  refine ⟨g,heq,?_⟩
  apply (holGerm u).subtype_injective
  rw [map_zero,eval₂_eq_eval_map,← eval₂_hom,eval₂_eq_eval_map,Polynomial.map_map]
  exact h0

theorem finite_germ_lift (j : A →+* holGerm u)
    (hj : ∀ a, holAt u (j a) = algebraMap A ℂ a)
    (L : IntermediateField A ℂ) [FiniteDimensional A L] [Algebra.IsSeparable A L] :
    ∃ ι : L →+* holGerm u, (∀ a, holAt u (ι a) = (a : ℂ)) ∧
      ∀ c : A, ι (algebraMap A L c) = j c := by
  let b := Field.powerBasisOfFiniteOfSeparable A L
  have h0 : aeval (L.val b.gen) (minpoly A b.gen) = 0 := by
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨g,hg,h0'⟩ := simple_germ_lift j hj _ _
    (Algebra.IsSeparable.isSeparable A b.gen) h0
  let : Algebra A (holGerm u) := j.toAlgebra
  let ev : holGerm u →ₐ[A] ℂ := ⟨holAt u, hj⟩
  have hr : aeval g (minpoly A b.gen) = 0 := h0'
  let ι := b.lift g hr
  have he : ev.comp ι = L.val := by
    apply b.algHom_ext
    rw [AlgHom.comp_apply]
    unfold ι
    rw [PowerBasis.lift_gen]
    exact hg
  exact ⟨ι.toRingHom, DFunLike.congr_fun he, fun c => ι.commutes c⟩
end DMM
