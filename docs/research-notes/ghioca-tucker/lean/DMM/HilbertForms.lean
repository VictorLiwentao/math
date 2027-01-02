import DMM.ConnectedCurve
import DMM.OcticOrigin

/-! The defining quintic and octic are nonzero coprime homogeneous forms
over every field of characteristic zero, without assumptions on t. -/
noncomputable section
namespace DMM.Hilbert
open MvPolynomial DMM.Specialize DMM.RegularSlice
variable {K : Type*} [Field K]

lemma third_hom (K : Type*) [Field K] : (fz (indets K)).IsHomogeneous 5 := by
  rw [← reduce_Fz]
  exact Fz_hom.map _

lemma third_ne (K : Type*) [Field K] : fz (indets K) ≠ 0 := by
  intro h
  have e := DMM.Connected.drop_f K
  rw [h,map_zero] at e
  exact fne_one K e.symm

lemma octic_hom (t : K) : (B (C t) (indets K)).IsHomogeneous 8 := by
  rw [vary_B]
  exact (B0_hom.map _).add ((shiftB_hom.map _).C_mul _)

lemma octic_ne [CharZero K] (t : K) : B (C t) (indets K) ≠ 0 := by
  intro h
  have e := axis_octic t
  rw [h,map_zero] at e
  exact (mul_ne_zero (C_ne_zero.mpr (by norm_num : (24:K) ≠ 0))
    (pow_ne_zero 8 (X_ne_zero _))) e.symm

lemma coprime_forms [CharZero K] (t : K) : IsRelPrime (fz (indets K)) (B (C t) (indets K)) := by
  apply relprime_lift (x := fun i => if (0:Fin 4) = i then 0 else X i)
  · intro i; split <;> simp
  · change DMM.Connected.dropCoord 0 (fz (indets K)) ≠ 0
    rw [DMM.Connected.drop_f]
    exact fne_one K
  · change _ ≤ (DMM.Connected.dropCoord 0 (fz (indets K))).totalDegree
    rw [DMM.Connected.drop_f]
    have le := degree_linear ![(0:Four K),X 1,X 2,0] (by intro i; fin_cases i <;> simp)
      (fz (point ![(0:Four K),X 1,X 2,X 3]))
    rw [drop_one] at le
    exact (fz_degree K).trans ((fz_line_degree K).trans le)
  · change IsRelPrime (DMM.Connected.dropCoord 0 (fz (indets K)))
      (DMM.Connected.dropCoord 0 (B (C t) (indets K)))
    rw [DMM.Connected.drop_f,DMM.Connected.drop_g]
    exact coprime_one t

end DMM.Hilbert
