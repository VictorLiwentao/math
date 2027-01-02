import DMM.RegularSliceOne

/-! Relative primality for the normal intersection. At X = W = 0
the restriction of the quadric is −Y² − Z². Two homogeneous Bézout
identities certify relative primality. Restriction from X = 0 to
X = W = 0 leaves this quadratic unchanged. -/
noncomputable section
namespace DMM.RegularNormal
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {R : Type*} [CommRing R]

lemma first_power {t x y d : R} (hf : d ∣ q ⟨0,x,y,0⟩) (hg : d ∣ B t ⟨0,x,y,0⟩) :
    d ∣ 128 * x^9 := by
  let a := -5*y^7 + 15*y^6*x + 9*y^5*x^2 - 52*y^4*x^3
    - 12*y^3*x^4 + 99*y^2*x^5 + 5*y*x^6 - 123*x^7
  have e : 128*x^9 = a*q ⟨0,x,y,0⟩ + (x-y)*B t ⟨0,x,y,0⟩ := by
    simp [a,q,B,b0]
    ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

lemma second_power {t x y d : R} (hf : d ∣ q ⟨0,x,y,0⟩) (hg : d ∣ B t ⟨0,x,y,0⟩) :
    d ∣ 128 * y^9 := by
  let a := 5*x^7 + 15*x^6*y - 9*x^5*y^2 - 50*x^4*y^3
    + 14*x^3*y^4 + 99*x^2*y^5 - 5*x*y^6 - 123*y^7
  have e : 128*y^9 = a*q ⟨0,x,y,0⟩ + (x+y)*B t ⟨0,x,y,0⟩ := by
    simp [a,q,B,b0]
    ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

variable {K : Type*} [Field K]

theorem coprime [CharZero K] (t : K) :
    IsRelPrime (q (point ![(0:Four K),X 1,X 2,0]))
      (B (C t) (point ![(0:Four K),X 1,X 2,0])) := by
  have h : IsRelPrime (X 1 : Four K) (X 2) := by
    have h₁ : Prime (X 1 : Four K) := X_prime
    rw [h₁.irreducible.isRelPrime_iff_not_dvd,X_dvd_X]
    decide
  have hu : IsUnit (128 : Four K) := by
    rw [← map_ofNat (C : K →+* Four K) 128]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (128:K) ≠ 0)).map _
  intro d hf hg
  change d ∣ q (⟨0,X 1,X 2,0⟩ : Point (Four K)) at hf
  change d ∣ B (C t) (⟨0,X 1,X 2,0⟩ : Point (Four K)) at hg
  exact (h.pow (m := 9) (n := 9)) (hu.dvd_mul_left.mp (first_power hf hg))
    (hu.dvd_mul_left.mp (second_power hf hg))

lemma qne (K : Type*) [Field K] : q (point ![(0:Four K),X 1,X 2,0]) ≠ 0 := by
  intro h
  have e := congrArg (aeval ![(0:K),1,0,0]) h
  simp [q,point] at e

lemma plane_eq (K : Type*) [Field K] :
    q (point ![(0:Four K),X 1,X 2,X 3]) = q (point ![(0:Four K),X 1,X 2,0]) := by
  simp [q,point]

lemma qne_one (K : Type*) [Field K] : q (point ![(0:Four K),X 1,X 2,X 3]) ≠ 0 :=
  (plane_eq K).trans_ne (qne K)

theorem coprime_one [CharZero K] (t : K) :
    IsRelPrime (q (point ![(0:Four K),X 1,X 2,X 3]))
      (B (C t) (point ![(0:Four K),X 1,X 2,X 3])) := by
  have e : aeval ![(0:Four K),X 1,X 2,0] (q (point ![(0:Four K),X 1,X 2,X 3])) =
      q (point ![(0:Four K),X 1,X 2,0]) := by simp [q,point]
  apply RegularSlice.relprime_lift (x := ![(0:Four K),X 1,X 2,0])
  · intro i; fin_cases i <;> simp
  · rw [e]; exact qne K
  · rw [e,plane_eq]
  · rw [e,RegularSlice.octic_plane]; exact coprime t

end DMM.RegularNormal
