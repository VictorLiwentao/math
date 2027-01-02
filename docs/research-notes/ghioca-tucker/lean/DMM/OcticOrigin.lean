import DMM.RegularSliceOne
import DMM.JacobianFamily

/-! All nonunit factors of the octic contain the origin. Restriction to
the W-axis preserves the degree, and every factor on this axis coprime
to W is a unit. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

variable {K : Type*} [Field K]

lemma octic_degree (t : K) : (B (C t) (indets K)).totalDegree ≤ 8 := by
  rw [vary_B]
  exact ((B0_hom.map _).add ((shiftB_hom.map _).C_mul _)).totalDegree_le

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma axis_octic (t : K) :
    aeval ![(0:Four K),0,0,X 3] (B (C t) (indets K)) = C (24:K) * X 3 ^ 8 := by
  simp [B,b0,point,indets,map_ofNat]

lemma axis_origin (d : Four K) :
    aeval (0:Fin 4 → K) (aeval ![(0:Four K),0,0,X 3] d) = aeval (0:Fin 4 → K) d := by
  have e : (aeval (R:=K) (0:Fin 4 → K)).comp (aeval ![(0:Four K),0,0,X 3]) =
      aeval (0:Fin 4 → K) := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp
  exact DFunLike.congr_fun e d

lemma octic_factor_origin [CharZero K] {t : K} {d : Four K}
    (hd : d ∣ B (C t) (indets K)) (hu : ¬ IsUnit d) : aeval (0:Fin 4 → K) d = 0 := by
  by_contra he
  have hc : IsUnit (C (24:K) : Four K) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (24:K) ≠ 0)).map _
  have hx : X (3:Fin 4) ^ 8 ≠ (0:Four K) := pow_ne_zero 8 (X_ne_zero _)
  have hr : IsRelPrime (X 3) (aeval ![(0:Four K),0,0,X 3] d) := by
    rw [X_prime.irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨z,hz⟩
    apply he
    rw [← axis_origin d,hz,map_mul,aeval_X,Pi.zero_apply,zero_mul]
  apply hu
  have hh : IsRelPrime (B (C t) (indets K)) d := by
    apply RegularSlice.relprime_lift (x := ![(0:Four K),0,0,X 3])
    · intro i; fin_cases i <;> simp
    · rw [axis_octic]
      exact mul_ne_zero hc.ne_zero hx
    · rw [axis_octic,totalDegree_mul_of_isDomain hc.ne_zero hx,totalDegree_C,
        totalDegree_X_pow,zero_add]
      exact octic_degree t
    · rw [axis_octic]
      intro p hp hg
      exact (hr.pow_left (m := 8)) (hc.dvd_mul_left.mp hp) hg
  exact hh hd (dvd_refl _)

end DMM.Specialize
