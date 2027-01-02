import DMM.RegularPrimeStable

/-! A Jacobian minor gives two tangent polynomial derivations. They
differentiate the complementary coordinates independently at any point
where the minor does not vanish. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K]

def jac (f g : Four K) (i j : Fin 4) : Four K :=
  pderiv i f * pderiv j g - pderiv j f * pderiv i g

def tangentDer (f g : Four K) (i j k : Fin 4) : FourDer K :=
  jac f g i j • pderiv k + jac f g j k • pderiv i + jac f g k i • pderiv j

lemma tangent_stable (f g : Four K) (i j k : Fin 4) :
    DStable (tangentDer f g i j k) (Ideal.span {f,g}) := by
  rw [Ideal.span_insert]
  apply stable_sup <;> apply stable_span <;>
    simp only [tangentDer,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,jac] <;> ring

lemma tangent_coord {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j)
    (f g : Four K) (u : Fin 4 → K) :
    tangentDer f g i j k (X k - C (u k)) = jac f g i j := by
  simp only [tangentDer,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,map_sub,
    pderiv_C,pderiv_X_self,pderiv_X_of_ne hki,pderiv_X_of_ne hkj,sub_zero,mul_zero,
    mul_one,add_zero]

lemma tangent_other {i j k l : Fin 4} (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (f g : Four K) (u : Fin 4 → K) :
    tangentDer f g i j k (X l - C (u l)) = 0 := by
  simp only [tangentDer,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,map_sub,
    pderiv_C,pderiv_X_of_ne hlk,pderiv_X_of_ne hli,pderiv_X_of_ne hlj,sub_zero,mul_zero,add_zero]

lemma free_coordinates (i j : Fin 4) :
    ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  have h : ∀ i j : Fin 4, ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by decide
  exact h i j

end DMM.Specialize
