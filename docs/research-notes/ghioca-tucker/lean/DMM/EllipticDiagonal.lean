import DMM.EllipticSegre

/-! The lifted lines map onto the entire corresponding forward images of
the diagonal, including the point of its affine chart at infinity. -/
namespace DMM.CM
open Set Function

theorem eta_diagonal : range (fun P : EP ℂ => eta (P,P)) = locus (K := ℂ) onDiagonal := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,rfl⟩
    refine ⟨_,seg_ne P P,⟨seg_q Complex.I_sq _ _ _ _,?_⟩,rfl⟩
    simp [pairSeg,seg,mul_comm]
  · rintro _ ⟨v,hv,⟨hq,hz⟩,rfl⟩
    change v 2 = 0 at hz
    change v 0 * v 3 - (v 1)^2 - (v 2)^2 = 0 at hq
    rw [hz,zero_pow (by decide),sub_zero,sub_eq_zero] at hq
    by_cases hw : v 3 = 0
    · rw [hw,mul_zero,eq_comm,sq_eq_zero_iff] at hq
      refine ⟨0,?_⟩
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨v 0 / 2,?_⟩
      funext k
      fin_cases k <;> simp [pairSeg,xPair,vector,seg,hq,hz,hw]
    · let x := v 1 / v 3
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
      let P : EP ℂ := .some x y ((eqn x y).mpr hy)
      refine ⟨P,?_⟩
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨v 3 / 2,?_⟩
      funext k
      fin_cases k <;> simp [pairSeg,P,xPair,x,vector,seg,hz] <;> field_simp
      exact hq.symm.trans (mul_comm _ _)
      ring

theorem eta_diag {t : ℂ} (ht : BaseFree t) (j : ℕ) :
    range (eta ∘ diagDir αCM βCM j) = (projectiveMap t ht)^[j] '' locus (K := ℂ) onDiagonal := by
  rw [← eta_diagonal,← range_comp]
  congr 1
  funext P
  exact (congrArg eta (torus_iterate αCM βCM P P j).symm).trans
    ((eta_torus ht).iterate_right j (P,P))

theorem eta_diag_image {t : ℂ} (ht : BaseFree t) (j : ℕ) :
    eta '' range (diagDir αCM βCM j) = (projectiveMap t ht)^[j] '' locus (K := ℂ) onDiagonal := by
  rw [← range_comp,eta_diag ht]
end DMM.CM
