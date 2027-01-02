import DMM.RegularSlice
import DMM.JacobianRank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The coefficient of Y⁵ in F_Z remains −1 on the plane and on the
line. Hence no positive-degree divisor of F_Z can become a unit upon
restriction. This lifts relative primality without any primeness
assumption on the equations. -/
noncomputable section
namespace DMM.RegularSlice
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {K : Type*} [Field K]

lemma degree_linear (x : Fin 4 → Four K) (hx : ∀ i, (x i).totalDegree ≤ 1) (p : Four K) :
    (aeval x p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial,algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hs))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hx i)).trans (Nat.mul_one _).le)

lemma relprime_lift {f g : Four K} {x : Fin 4 → Four K}
    (hx : ∀ i, (x i).totalDegree ≤ 1) (hne : aeval x f ≠ 0)
    (hdeg : f.totalDegree ≤ (aeval x f).totalDegree)
    (h : IsRelPrime (aeval x f) (aeval x g)) : IsRelPrime f g := by
  intro d hd hg
  have hu := h (map_dvd (aeval x) hd) (map_dvd (aeval x) hg)
  have h0 : (aeval x d).totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa using (totalDegree_le_of_dvd_of_isDomain hu.dvd (one_ne_zero : (1 : Four K) ≠ 0))
  obtain ⟨e,rfl⟩ := hd
  rw [map_mul] at hne hdeg
  obtain ⟨hd',he'⟩ := mul_ne_zero_iff.mp hne
  have hd : d ≠ 0 := fun e => hd' (by rw [e,map_zero])
  have he : e ≠ 0 := fun u => he' (by rw [u,map_zero])
  rw [totalDegree_mul_of_isDomain hd he,totalDegree_mul_of_isDomain hd' he',h0,zero_add] at hdeg
  have dz : d.totalDegree = 0 := by
    have hh := degree_linear x hx e
    omega
  have eq := totalDegree_eq_zero_iff_eq_C.mp dz
  have hcoeff : d.coeff 0 ≠ 0 := fun z => hd (eq.trans (by rw [z,map_zero]))
  rw [eq]
  exact (isUnit_iff_ne_zero.mpr hcoeff).map C

lemma drop_both (K : Type*) [Field K] :
    aeval ![(0:Four K),X 1,0,0] (fz (point ![(0:Four K),X 1,X 2,0])) =
      -(X 1 ^ 5 : Four K) := by
  simp [point,fz]

lemma drop_one (K : Type*) [Field K] :
    aeval ![(0:Four K),X 1,X 2,0] (fz (point ![(0:Four K),X 1,X 2,X 3])) =
      fz (point ![(0:Four K),X 1,X 2,0]) := by
  simp [point,fz]

lemma fne (K : Type*) [Field K] : fz (point ![(0:Four K),X 1,X 2,0]) ≠ 0 := by
  intro h
  have e := drop_both K
  rw [h,map_zero] at e
  exact (neg_ne_zero.mpr (pow_ne_zero 5 (X_ne_zero (1:Fin 4)))) e.symm

lemma fne_one (K : Type*) [Field K] : fz (point ![(0:Four K),X 1,X 2,X 3]) ≠ 0 := by
  intro h
  have e := drop_one K
  rw [h,map_zero] at e
  exact fne K e.symm

lemma fz_degree (K : Type*) [Field K] : (fz (indets K)).totalDegree ≤ 5 := by
  rw [← Specialize.reduce_Fz K]
  exact (Specialize.Fz_hom.map _).totalDegree_le

lemma fz_plane_degree (K : Type*) [Field K] :
    (fz (point ![(0:Four K),X 1,X 2,X 3])).totalDegree ≤ 5 := by
  have e : aeval ![(0:Four K),X 1,X 2,X 3] (fz (indets K)) =
      fz (point ![(0:Four K),X 1,X 2,X 3]) := by
    simp [indets,point,fz]
  rw [← e]
  exact (degree_linear _ (by intro i; fin_cases i <;> simp) _).trans (fz_degree K)

lemma fz_line_degree (K : Type*) [Field K] :
    5 ≤ (fz (point ![(0:Four K),X 1,X 2,0])).totalDegree := by
  have e := degree_linear ![(0:Four K),X 1,0,0] (by intro i; fin_cases i <;> simp)
    (fz (point ![(0:Four K),X 1,X 2,0]))
  rwa [drop_both,totalDegree_neg,totalDegree_X_pow] at e

lemma octic_plane (t : K) :
    aeval ![(0:Four K),X 1,X 2,0] (B (C t) (point ![(0:Four K),X 1,X 2,X 3])) =
      B (C t) (point ![(0:Four K),X 1,X 2,0]) := by
  simp [B,b0,point]

theorem coprime_one [CharZero K] (t : K) :
    IsRelPrime (fz (point ![(0:Four K),X 1,X 2,X 3]))
      (B (C t) (point ![(0:Four K),X 1,X 2,X 3])) := by
  apply relprime_lift (x := ![(0:Four K),X 1,X 2,0])
  · intro i; fin_cases i <;> simp
  · rw [drop_one]; exact fne K
  · rw [drop_one]; exact (fz_plane_degree K).trans (fz_line_degree K)
  · rw [drop_one,octic_plane]; exact coprime t

end DMM.RegularSlice
