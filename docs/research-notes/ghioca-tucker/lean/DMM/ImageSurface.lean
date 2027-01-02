import DMM.ObstructionAmbientLifts
import DMM.QuadricPrime
import DMM.Contraction
import Mathlib.Algebra.MvPolynomial.Funext

/-! From arbitrary homogeneous projective maps to an actual prime
equation of the image of Q. The equation is on the full affine cone. -/
namespace DMM
open MvPolynomial Function
noncomputable section
variable {K : Type*} [Field K] {g : P3 K → P3 K}

def Substitution (f : (Fin 4 → K) → (Fin 4 → K)) (φ : Four K →ₐ[K] Four K) :=
  ∀ (x : Fin 4 → K) (p : Four K), aeval x (φ p) = aeval (f x) p

theorem pull_forms [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (hG : PresentedByForms G m) :
    ∃ φ : Four K →ₐ[K] Four K, Substitution G.map φ ∧ φ.toRingHom.Finite := by
  obtain ⟨w,hdeg,hw⟩ := hG
  exact ⟨aeval w,eval_forms hw,finite_forms hm hdeg hw⟩

theorem quadric_pull_iff [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (hG : PresentedByForms G m)
    {φ : Four K →ₐ[K] Four K} (ev : Substitution G.map φ) (p : Four K) :
    q (indets K) ∣ φ p ↔ p ∈ coneIdeal (g '' quadricSet K) := by
  rw [quadric_dvd,coneIdeal,mem_vanishingIdeal_iff,← cone_image hm hG]
  constructor
  · rintro h _ ⟨v,⟨hv,w,hw,hq,he⟩,rfl⟩
    rw [← ev]
    apply h v hv
    obtain ⟨c,ec⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he.symm
    rw [← ec,scale_quadric,hq,mul_zero]
  · intro h v hv hq
    rw [ev]
    exact h _ ⟨v,⟨hv,v,hv,hq,rfl⟩,rfl⟩

theorem quadric_image_equation [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (hG : PresentedByForms G m) :
    ∃ p : Four K, Prime p ∧ ∀ h, p ∣ h ↔ h ∈ coneIdeal (g '' quadricSet K) := by
  obtain ⟨φ,ev,hf⟩ := pull_forms hm hG
  obtain ⟨p,hp,e⟩ := image_equation φ.toRingHom hf (finite_injective φ hf) (quadric_prime K)
  exact ⟨p,hp,fun h => (e h).trans (quadric_pull_iff hm hG ev h)⟩

theorem residual_equation [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (hG : PresentedByForms G m)
    {φ : Four K →ₐ[K] Four K} (ev : Substitution G.map φ) (hf : φ.toRingHom.Finite)
    {p : Four K} (hp : Prime p) (he : p ∈ coneIdeal (g '' quadricSet K)) :
    ∃ (e : ℕ) (r : Four K), 0 < e ∧ φ p = q (indets K)^e * r ∧ ¬ q (indets K) ∣ r := by
  have ne := (map_ne_zero_iff φ (finite_injective φ hf)).mpr hp.ne_zero
  have hd := (quadric_pull_iff hm hG ev p).mpr he
  obtain ⟨r,hr,hn⟩ := (FiniteMultiplicity.of_prime_left
    (quadric_prime K) ne).exists_eq_pow_mul_and_not_dvd
  refine ⟨_,r,?_,hr,hn⟩
  by_contra! h
  rw [hr,Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hd
  exact hn hd
end
end DMM
