import DMM.TransportResult
import DMM.SurfaceImage
import DMM.ReducedResult

/-! Vanishing ideals of the two punctured cones. Primeness and one
nonzero point let us remove the origin in the Nullstellensatz. -/
namespace DMM.Relative
open Set Function MvPolynomial Specialize
noncomputable section
variable {K : Type*} [Field K] {t : K}

lemma prime_equations [IsAlgClosed K] {Y : Set (P3 K)} (S : Set (Four K))
    (hp : (Ideal.span S).IsPrime) (ne : (puncturedCone Y).Nonempty)
    (equations : ∀ x, x ∈ puncturedCone Y ↔ x ≠ 0 ∧ ∀ p ∈ S, aeval x p = 0) :
    ClosedByForms Y ∧ coneIdeal Y = Ideal.span S := by
  have sub : Ideal.span S ≤ coneIdeal Y := by
    apply Ideal.span_le.mpr
    intro f hf
    exact mem_vanishingIdeal_iff.mpr (fun x hx => ((equations x).mp hx).2 _ hf)
  constructor
  · intro x hx out
    have bad : ¬ (∀ p ∈ S, aeval x p = 0) := by
      intro h
      exact out ((equations x).mpr ⟨hx,h⟩).choose_spec
    push Not at bad
    obtain ⟨p,hs,he⟩ := bad
    exact ⟨p,mem_vanishingIdeal_iff.mp (sub (Ideal.subset_span hs)),he⟩
  · apply le_antisymm _ sub
    obtain ⟨v,hv⟩ := ne
    have nz := ((equations v).mp hv).1
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    have free : X i ∉ Ideal.span S := by
      intro h
      have e := mem_vanishingIdeal_iff.mp (sub h) _ hv
      rw [aeval_X] at e
      exact hi e
    intro p he
    have mul : X i * p ∈ Ideal.span S := by
      rw [← hp.isRadical.radical,← vanishingIdeal_zeroLocus_eq_radical (K := K),
        mem_vanishingIdeal_iff]
      intro x hx
      rw [map_mul,aeval_X]
      by_cases h : x = 0
      · rw [h,Pi.zero_apply,zero_mul]
      have hY := (equations x).mpr ⟨h,fun f hf => hx _ (Ideal.subset_span hf)⟩
      rw [mem_vanishingIdeal_iff.mp he x hY,mul_zero]
    exact (hp.mem_or_mem mul).resolve_left free

lemma punctured_locus (P : Point K → Prop)
    (scale : ∀ c v, P v → P (scaled c v)) (x : Fin 4 → K) :
    x ∈ puncturedCone (locus P) ↔ x ≠ 0 ∧ P (point x) := by
  constructor
  · rintro ⟨hx,v,hv,h,e⟩
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp e.symm
    refine ⟨hx,?_⟩
    rw [← hc]
    exact scale c (point v) h
  · exact fun ⟨hx,h⟩ => ⟨hx,x,hx,h,rfl⟩

lemma cone_curve (t : K) (x : Fin 4 → K) :
    x ∈ puncturedCone (locus (onCurve t)) ↔ x ≠ 0 ∧ onCurve t (point x) := by
  apply punctured_locus
  intro c v h
  have e : fz (scaled c v) = c^5 * fz v := congrArg Point.z (homogeneous t c v)
  exact ⟨by rw [octic_homogeneous,h.1,mul_zero],by rw [e,h.2,mul_zero]⟩

lemma cone_surface (t : K) (x : Fin 4 → K) :
    x ∈ puncturedCone (residualSurface t) ↔ x ≠ 0 ∧ B t (point x) = 0 := by
  apply punctured_locus (fun p => B t p = 0)
  intro c v h
  rw [octic_homogeneous,h,mul_zero]

variable [IsAlgClosed K]

theorem curve_ideal (ht : RegularFiber t) :
    ClosedByForms (locus (onCurve t)) ∧ coneIdeal (locus (onCurve t)) =
      Ideal.span {fz (indets K),B (C t) (indets K)} := by
  obtain ⟨v,hv,h,_⟩ := curve_meets_tangent t 0
  apply prime_equations _ ht.curve ⟨v,(cone_curve t v).mpr ⟨hv,h⟩⟩
  intro x
  rw [cone_curve]
  simp [-aeval_eq_eval,onCurve,eval_third,eval_octic,and_comm]

theorem surface_ideal (ht : RegularFiber t) :
    ClosedByForms (residualSurface t) ∧ coneIdeal (residualSurface t) =
      Ideal.span {B (C t) (indets K)} := by
  obtain ⟨v,hv,h,_⟩ := curve_meets_tangent t 0
  apply prime_equations _ ((Ideal.span_singleton_prime ht.octic.ne_zero).mpr ht.octic)
    ⟨v,(cone_surface t v).mpr ⟨hv,h.1⟩⟩
  intro x
  rw [cone_surface]
  simp [-aeval_eq_eval,eval_octic]

end
end DMM.Relative
