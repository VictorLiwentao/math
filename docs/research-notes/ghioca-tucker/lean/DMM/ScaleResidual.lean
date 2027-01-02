import DMM.ScaleEquation
import DMM.QuadricPrime

/-! Scaling of the part of a pulled-back equation left after removing
a prescribed multiplicity of the quadric. -/
namespace DMM
open MvPolynomial
variable {K : Type*} [Field K]

theorem scalePoly_quadric (c : K) :
    scalePoly c (q (indets K)) = C (c^2) * q (indets K) := by
  simp only [scalePoly,q,indets,point,map_sub,map_mul,map_pow,aeval_X]
  ring

theorem quadric_pow_semiInvariant (K : Type*) [Field K] (e : ℕ) :
    SemiInvariant (q (indets K)^e) := by
  intro c hc
  refine ⟨(C (c^2))^e, ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc)).map C).pow e,?_⟩
  rw [map_pow,scalePoly_quadric,mul_pow]

theorem residual_semiInvariant [Infinite K] {P R : Four K}
    {F : (Fin 4 → K) → Fin 4 → K} {m e : ℕ} (φ : Four K →ₐ[K] Four K)
    (hφ : ∀ (x : Fin 4 → K) (p : Four K), aeval x (φ p) = aeval (F x) p)
    (hF : ∀ (c : K) (x : Fin 4 → K), F (c • x) = c ^ m • F x)
    (hP : SemiInvariant P) (h : φ P = q (indets K)^e * R) : SemiInvariant R := by
  apply cancel_semiInvariant (quadric_pow_semiInvariant K e) (pow_ne_zero e (quadric_prime K).ne_zero)
  rw [← h]
  exact pull_semiInvariant φ hφ hF hP

end DMM
