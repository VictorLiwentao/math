import DMM.EllipticProjection

/-! Semiconjugacy of [2+i] with the explicit quintic rational map,
including its poles, branch points and the point at infinity. -/
noncomputable section
namespace DMM.CM
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {i : K}

theorem lattes_cross (hi : i^2 = -1) (P : EP K) :
    (latPair i (xPair P)).2 * (xPair (alpha hi P)).1 =
      (latPair i (xPair P)).1 * (xPair (alpha hi P)).2 := by
  cases P with
  | zero =>
    change (latPair i (1,0)).2 * (xPair (alpha hi 0)).1 =
      (latPair i (1,0)).1 * (xPair (alpha hi 0)).2
    rw [map_zero]
    simp [xPair,latPair,b]
  | some x y h =>
    change b i x 1 * (xPair (alpha hi (Point.some _ _ h))).1 =
      a i x 1 * (xPair (alpha hi (Point.some _ _ h))).2
    by_cases hy : y = 0
    · have he := (eqn x y).mp h
      have hn : y = (E K).negY x y := by rw [negY_E,hy,neg_zero]
      rw [alpha_apply,Point.add_self_of_Y_eq hn,zero_add]
      simp only [rot,xPair,mul_one,a,b]
      grind only
    by_cases hd : doubleX x = -x
    · exact exceptional_add hi h hy hd
    obtain ⟨h',he⟩ := doubleXY h hy
    rw [alpha_apply,he]
    simp only [rot,Point.add_of_X_ne hd,xPair,mul_one]
    exact rot_addX_generic hi h hy hd rfl rfl

theorem lattes_semiconjugate (hi : i^2 = -1) (P : EP K) :
    ∃ c : K, c ≠ 0 ∧ latPair i (xPair P) = c • xPair (alpha hi P) := by
  have he := lattes_cross hi P
  have hn : latPair i (xPair P) ≠ 0 := by
    intro h
    obtain ⟨h₁,h₂⟩ := Prod.mk_eq_zero.mp h
    exact xPair_ne P (Prod.ext (lattes_base hi _ _ h₁ h₂).1 (lattes_base hi _ _ h₁ h₂).2)
  generalize latPair i (xPair P) = y at he hn ⊢
  generalize alpha hi P = Q at he ⊢
  cases Q with
  | zero =>
    simp only [xPair,mul_one,mul_zero] at he
    refine ⟨y.1,fun h => hn (Prod.ext h he),?_⟩
    exact Prod.ext (mul_one _).symm (he.trans (mul_zero _).symm)
  | some x z h =>
    simp only [xPair,mul_one] at he
    refine ⟨y.2,fun h => hn (Prod.ext (he.symm.trans (by rw [h,zero_mul]; rfl)) h),?_⟩
    exact Prod.ext he.symm (mul_one _).symm

end DMM.CM
