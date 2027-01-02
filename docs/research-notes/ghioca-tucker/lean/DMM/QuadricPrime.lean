import DMM.ObstructionAmbientIdeals
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Division

/-! The equation XW − Y² − Z² is prime over every field.
A factor independent of W divides the first difference in W, hence X. -/
noncomputable section
namespace DMM
open MvPolynomial
variable {K : Type*} [Field K]

def setW (c : Four K) : Four K →ₐ[K] Four K :=
  aeval (fun j => if j = (3:Fin 4) then c else X j)

lemma setW_const (c p : Four K) (h : degreeOf 3 p = 0) : setW c p = p := by
  refine hom_congr_vars (f₁ := (setW c).toRingHom)
    (f₂ := RingHom.id (Four K)) ?_ ?_ (rfl : p = p)
  · ext x
    simp [setW,algebraMap_eq]
  · intro j hj _
    have hn : j ≠ 3 := by
      rintro rfl
      exact (mem_vars_iff_degreeOf_ne_zero.mp hj) h
    simp [setW,hn]

lemma quadric_first_difference (K : Type*) [Field K] :
    setW 1 (q (indets K)) - setW 0 (q (indets K)) = X 0 := by
  simp [setW,q,indets,point]

lemma quadric_factor_unit (p : Four K) (hd : degreeOf 3 p = 0)
    (h : p ∣ q (indets K)) : IsUnit p := by
  have e (c : Four K) : p ∣ setW c (q (indets K)) := by
    have d := map_dvd (setW c) h
    rwa [setW_const c p hd] at d
  have d := dvd_sub (e 1) (e 0)
  rw [quadric_first_difference] at d
  obtain ⟨r,hr⟩ := d
  rcases X_prime.irreducible.isUnit_or_isUnit hr with hp|hu
  · exact hp
  · have div : X (0:Fin 4) ∣ q (indets K) := by
      apply dvd_trans _ h
      rw [hr]
      simpa using mul_dvd_mul_left p (hu.dvd : r ∣ (1 : Four K))
    obtain ⟨s,hs⟩ := div
    have he := eval_quad (![0,1,0,0] : Fin 4 → K)
    rw [hs,map_mul,aeval_X] at he
    simp [point,q] at he

lemma quadric_degreeW (K : Type*) [Field K] :
    degreeOf 3 (q (indets K)) ≤ 1 := by
  change degreeOf 3 ((X 0 * X 3 - X 1 ^ 2 - X 2 ^ 2) : Four K) ≤ 1
  apply (degreeOf_sub_le _ _ _).trans
  apply max_le
  · apply (degreeOf_sub_le _ _ _).trans
    apply max_le
    · apply (degreeOf_mul_le _ _ _).trans
      rw [degreeOf_X_of_ne (by decide : (3 : Fin 4) ≠ 0),degreeOf_X_self]
    · rw [degreeOf_X_pow_of_ne _ (by decide : (3 : Fin 4) ≠ 1)]
      exact Nat.zero_le _
  · rw [degreeOf_X_pow_of_ne _ (by decide : (3 : Fin 4) ≠ 2)]
    exact Nat.zero_le _

theorem quadric_prime (K : Type*) [Field K] : Prime (q (indets K)) := by
  have ne : q (indets K) ≠ 0 := by
    intro h
    have e := eval_quad (![1,0,0,1] : Fin 4 → K)
    rw [h,map_zero] at e
    norm_num [point,q] at e
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    have e := (hu.map (aeval (0 : Fin 4 → K))).ne_zero
    rw [eval_quad] at e
    simp [q,point] at e
  · intro p r h
    have hne : p*r ≠ 0 := h ▸ ne
    obtain ⟨hp,hr⟩ := mul_ne_zero_iff.mp hne
    have hw := quadric_degreeW K
    rw [h,degreeOf_mul_eq hp hr] at hw
    rcases (show degreeOf 3 p = 0 ∨ degreeOf 3 r = 0 from by omega) with h₁|h₂
    · exact Or.inl (quadric_factor_unit p h₁ ⟨r,h⟩)
    · exact Or.inr (quadric_factor_unit r h₂ ⟨p,h.trans (mul_comm _ _)⟩)

theorem quadric_dvd [IsAlgClosed K] (h : Four K) :
    q (indets K) ∣ h ↔
      ∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → aeval x h = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ x _ hx
    rw [map_mul,eval_quad,hx,zero_mul]
  · intro hh
    obtain ⟨r,hr,⟨s,hs⟩,hv⟩ := common_prime (K := K)
    have hu := ((quadric_prime K).irreducible.isUnit_or_isUnit hs).resolve_left hr.not_isUnit
    rw [hs]
    apply dvd_trans _ (hv h hh)
    simpa using mul_dvd_mul_left r (hu.dvd : s ∣ (1 : Four K))
end DMM
