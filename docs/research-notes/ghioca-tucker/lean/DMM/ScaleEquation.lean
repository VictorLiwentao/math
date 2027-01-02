import DMM.ObstructionAmbientImage
import Mathlib.Algebra.MvPolynomial.Funext

/-! Scaling characters of cone equations and their pullback cofactors. -/
noncomputable section
namespace DMM
open MvPolynomial

variable {K : Type*} [Field K]

/-- Substitution along a homothety. -/
def scalePoly (c : K) : Four K →ₐ[K] Four K :=
  aeval (fun i => C c * X i)

lemma scalePoly_eval (c : K) (p : Four K) (x : Fin 4 → K) :
    aeval x (scalePoly c p) = aeval (c • x) p := by
  have e : (aeval x).comp (scalePoly c) = (aeval (c • x) : Four K →ₐ[K] K) := by
    ext i
    simp [scalePoly]
  exact DFunLike.congr_fun e p

lemma scalePoly_inv (c : K) (hc : c ≠ 0) (p : Four K) :
    scalePoly c (scalePoly c⁻¹ p) = p := by
  have e : (scalePoly c).comp (scalePoly c⁻¹) = AlgHom.id K (Four K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,scalePoly,aeval_X,map_mul,aeval_C,algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  exact DFunLike.congr_fun e p

/-- Semi-invariance under the multiplicative group. Units in the polynomial
ring over a field are exactly its nonzero constants. -/
def SemiInvariant (P : Four K) : Prop :=
  ∀ c : K, c ≠ 0 → ∃ u : Four K, IsUnit u ∧ scalePoly c P = u * P

theorem cone_semiInvariant {Y : Set (P3 K)} {P : Four K}
    (h : ∀ p, P ∣ p ↔ p ∈ coneIdeal Y) : SemiInvariant P := by
  have dvd (d : K) (hd : d ≠ 0) : P ∣ scalePoly d P := by
    apply (h _).mpr
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [scalePoly_eval]
    exact mem_vanishingIdeal_iff.mp ((h P).mp (dvd_refl P)) _ (cone_stable hx hd)
  intro c hc
  have e := map_dvd (scalePoly c) (dvd c⁻¹ (inv_ne_zero hc))
  rw [scalePoly_inv c hc] at e
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd (dvd c hc) e
  exact ⟨u,u.isUnit,hu.symm.trans (mul_comm _ _)⟩

lemma scalePoly_lift [Infinite K] (P : Four K)
    {F : (Fin 4 → K) → Fin 4 → K} {m : ℕ} (φ : Four K →ₐ[K] Four K)
    (hφ : ∀ (x : Fin 4 → K) (p : Four K), aeval x (φ p) = aeval (F x) p)
    (hF : ∀ (c : K) (x : Fin 4 → K), F (c • x) = c ^ m • F x)
    (c : K) : scalePoly c (φ P) = φ (scalePoly (c^m) P) := by
  apply MvPolynomial.funext
  intro x
  rw [← aeval_eq_eval x, scalePoly_eval, hφ, hφ, scalePoly_eval, hF]

theorem pull_semiInvariant [Infinite K] {P : Four K}
    {F : (Fin 4 → K) → Fin 4 → K} {m : ℕ} (φ : Four K →ₐ[K] Four K)
    (hφ : ∀ (x : Fin 4 → K) (p : Four K), aeval x (φ p) = aeval (F x) p)
    (hF : ∀ (c : K) (x : Fin 4 → K), F (c • x) = c ^ m • F x)
    (hP : SemiInvariant P) : SemiInvariant (φ P) := by
  intro c hc
  obtain ⟨v,hv,ev⟩ := hP (c^m) (pow_ne_zero _ hc)
  refine ⟨φ v, hv.map φ, ?_⟩
  rw [scalePoly_lift P φ hφ hF c,ev,map_mul]

lemma scalePoly_associated {P : Four K} (hP : SemiInvariant P) (c : K) (hc : c ≠ 0) :
    Associated P (scalePoly c P) := by
  obtain ⟨u,⟨v,rfl⟩,hu⟩ := hP c hc
  exact ⟨v, (mul_comm _ _).trans hu.symm⟩

theorem cancel_semiInvariant {P Q : Four K} (hP : SemiInvariant P)
    (hne : P ≠ 0) (hPQ : SemiInvariant (P * Q)) : SemiInvariant Q := by
  intro c hc
  have h := scalePoly_associated hPQ c hc
  rw [map_mul] at h
  obtain ⟨u,hu⟩ := Associated.of_mul_left h (scalePoly_associated hP c hc) hne
  exact ⟨u,u.isUnit,hu.symm.trans (mul_comm _ _)⟩

theorem factor_semiInvariant [Infinite K] {P Q : Four K}
    {F : (Fin 4 → K) → Fin 4 → K} {m : ℕ} (φ : Four K →ₐ[K] Four K)
    (hφ : ∀ (x : Fin 4 → K) (p : Four K), aeval x (φ p) = aeval (F x) p)
    (hF : ∀ (c : K) (x : Fin 4 → K), F (c • x) = c ^ m • F x)
    (hP : SemiInvariant P) (hne : P ≠ 0) (hQ : φ P = P * Q) :
    SemiInvariant Q := by
  apply cancel_semiInvariant hP hne
  rw [← hQ]
  exact pull_semiInvariant φ hφ hF hP

end DMM
