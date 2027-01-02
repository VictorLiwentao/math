import DMM.ObstructionAmbientIdeals
import Mathlib.RingTheory.IntegralClosure.GoingDown

/-! The reduced equation of a finite image of an irreducible hypersurface.
Going down rules out a second independent equation on the image. -/
namespace DMM
noncomputable section

variable {R S : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]

omit [IsDomain R] in
lemma prime_in_ideal {I : Ideal R} (hI : I.IsPrime) (hne : I ≠ ⊥) :
    ∃ p : R, Prime p ∧ p ∈ I := by
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h0 rfl).elim
  | h₂ u hu => exact (hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)).elim
  | h₃ a b ha hb ih =>
    rcases hI.mem_or_mem hx with h|h
    · exact ⟨b,hb,h⟩
    · exact ih h ha

lemma below_prime {I : Ideal S} (hI : I.IsPrime) {q : S} (hq : Prime q)
    (lt : I < Ideal.span {q}) : I = ⊥ := by
  by_contra h
  obtain ⟨r,hr,hi⟩ := prime_in_ideal hI h
  have hd : q ∣ r := Ideal.mem_span_singleton.mp (lt.le hi)
  have eq := hq.irreducible.associated_of_dvd hr.irreducible hd
  exact lt.not_ge ((Ideal.span_singleton_le_iff_mem _).mpr (I.mem_of_dvd eq.dvd' hi))

theorem image_equation [IsIntegrallyClosed R] (φ : R →+* S)
    (hf : φ.Finite) (hi : Function.Injective φ) {q : S} (hq : Prime q) :
    ∃ p : R, Prime p ∧ ∀ h : R, p ∣ h ↔ q ∣ φ h := by
  let : Algebra R S := φ.toAlgebra
  let : Module.Finite R S := hf
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hi
  let J := Ideal.span {q}
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have ne : J.under R ≠ ⊥ := Ideal.under_ne_bot R
    (mt Ideal.span_singleton_eq_bot.mp hq.ne_zero)
  obtain ⟨p,hp,h⟩ := prime_in_ideal (I := J.under R) (by infer_instance) ne
  have hP := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have he : Ideal.span {p} = J.under R := by
    by_contra hn
    have lt := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr h) hn
    obtain ⟨P,hl,hp',hover⟩ := Ideal.exists_ideal_lt_liesOver_of_lt J lt
    have he := P.over_def (Ideal.span {p})
    rw [below_prime hp' hq hl] at he
    have hz : φ p = 0 := show p ∈ (⊥ : Ideal S).under R from
      he ▸ Ideal.mem_span_singleton.mpr (dvd_refl p)
    exact hp.ne_zero (hi (hz.trans (map_zero φ).symm))
  refine ⟨p,hp,fun x => ?_⟩
  rw [← Ideal.mem_span_singleton,he,← Ideal.mem_span_singleton]
  rfl
end
end DMM
