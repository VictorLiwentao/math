import DMM.TorsionLift
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! On the line X = W = 0 the perturbation vanishes. Homogeneous Bézout
identities for the two remaining binary forms give powers of Y and Z.
Thus the forms are relatively prime in the full polynomial ring. -/
noncomputable section
namespace DMM.RegularSlice
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {R : Type*} [CommRing R]

lemma first_power {t x y d : R} (hf : d ∣ fz ⟨0,x,y,0⟩) (hg : d ∣ B t ⟨0,x,y,0⟩) :
    d ∣ 4108400 * x^12 := by
  let a := 27309440*y^7 - 69313915*y^6*x - 39238122*y^5*x^2 + 146578557*y^4*x^3
    + 64038865*y^3*x^4 - 148658883*y^2*x^5 + 1883530*y*x^6 + 52289685*x^7
  let b := 10923776*y^4 - 5878014*y^3*x - 46021696*y^2*x^2 + 30107157*y*x^3 + 11279617*x^4
  have e : 4108400*x^12 = a*fz ⟨0,x,y,0⟩ + b*B t ⟨0,x,y,0⟩ := by
    simp [a,b,fz,B,b0]
    ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

lemma second_power {t x y d : R} (hf : d ∣ fz ⟨0,x,y,0⟩) (hg : d ∣ B t ⟨0,x,y,0⟩) :
    d ∣ 4108400 * y^12 := by
  let a := -17890715*x^7 - 45964870*x^6*y + 24742957*x^5*y^2 + 90637665*x^4*y^3
    - 43316003*x^3*y^4 - 109069562*x^2*y^5 - 9078715*x*y^6 + 33201040*y^7
  let b := -3578143*x^4 - 19927403*x^3*y - 14758416*x^2*y^2 + 24572706*x*y^3 + 14102096*y^4
  have e : 4108400*y^12 = a*fz ⟨0,x,y,0⟩ + b*B t ⟨0,x,y,0⟩ := by
    simp [a,b,fz,B,b0]
    ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

theorem coprime {K : Type*} [Field K] [CharZero K] (t : K) :
    IsRelPrime (fz (point ![(0 : Four K), X 1, X 2, 0]))
      (B (C t) (point ![(0 : Four K), X 1, X 2, 0])) := by
  have h : IsRelPrime (X 1 : Four K) (X 2) := by
    have h₁ : Prime (X 1 : Four K) := X_prime
    rw [h₁.irreducible.isRelPrime_iff_not_dvd,X_dvd_X]
    decide
  have hu : IsUnit (4108400 : Four K) := by
    rw [← map_ofNat (C : K →+* Four K) 4108400]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (4108400:K) ≠ 0)).map _
  intro d hf hg
  change d ∣ fz (⟨0,X 1,X 2,0⟩ : Point (Four K)) at hf
  change d ∣ B (C t) (⟨0,X 1,X 2,0⟩ : Point (Four K)) at hg
  exact (h.pow (m := 12) (n := 12)) (hu.dvd_mul_left.mp (first_power hf hg))
    (hu.dvd_mul_left.mp (second_power hf hg))

end DMM.RegularSlice
