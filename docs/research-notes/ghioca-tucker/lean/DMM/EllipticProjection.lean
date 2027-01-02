import DMM.EllipticDouble

/-! The quotient map from E to the projective line. The exceptional
doubling fibre requires both possible signs of the y-coordinate. -/
noncomputable section
namespace DMM.CM
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K]

def xPair : EP K → K × K
  | .zero => (1,0)
  | .some x _ _ => (x,1)

omit [CharZero K] in
lemma xPair_ne (P : EP K) : xPair P ≠ 0 := by
  cases P <;> simp [xPair,Prod.mk_eq_zero]

lemma double_collision {x y w : K} (h : (E K).Nonsingular x y) (hy : y ≠ 0)
    (hw : w = doubleW x (-x)) : (2-w)*x^2 + w = 0 := by
  have he := (eqn x y).mp h
  have hn : x^3-x ≠ 0 := he ▸ pow_ne_zero 2 hy
  have hx : x ≠ 0 := by rintro rfl; simp at hn
  rw [doubleW] at hw
  have eq := (eq_div_iff (mul_ne_zero (two_ne_zero : (2:K) ≠ 0) hn)).mp (eq_sub_iff_add_eq.mp hw)
  apply mul_left_cancel₀ hx
  linear_combination -eq/2

lemma collision_neg {x y i : K} (h : (E K).Nonsingular x y) (hy : y ≠ 0)
    (hw : -i = doubleW x (-x)) : b i x 1 = 0 := by
  have e := double_collision h hy hw
  simpa [b,sub_eq_add_neg] using e

lemma collision_pos {x y i : K} (hi : i^2 = -1) (h : (E K).Nonsingular x y) (hy : y ≠ 0)
    (hw : i = doubleW x (-x)) : b i x 1 * x = a i x 1 := by
  have e := double_collision h hy hw
  have eq : (2+i)*x^2-i = -(x^2+(-1+2*i)) := by grind only
  simp only [a,b,one_pow,mul_one,one_mul,eq,neg_sq]
  exact mul_comm _ _

variable [DecidableEq K]

lemma exceptional_add {x y i : K} (hi : i^2 = -1)
    (h : (E K).Nonsingular x y) (hy : y ≠ 0) (hd : doubleX x = -x) :
    b i x 1 * (xPair (alpha hi (Point.some _ _ h))).1 =
      a i x 1 * (xPair (alpha hi (Point.some _ _ h))).2 := by
  let P := Point.some _ _ h
  obtain ⟨h',he⟩ := doubleXY h hy
  have cases : P + P = rot hi P ∨ P + P = -rot hi P := by
    unfold P
    rw [he]
    exact (Point.X_eq_iff (h₁ := h') (h₂ := multI_valid hi h)).mp hd
  rcases cases with hp|hn
  · have hw : i = doubleW x (-x) := by
      unfold P at hp
      rw [he] at hp
      have e := (Point.some.inj hp).2
      rw [hd] at e
      exact mul_right_cancel₀ hy e.symm
    have hα : alpha hi P = -P := by rw [alpha_apply,hp,← rot_add, hp,rot_sq]
    change b i x 1 * (xPair (alpha hi P)).1 = a i x 1 * (xPair (alpha hi P)).2
    rw [hα]
    simpa only [P,Point.neg_some,xPair,mul_one] using collision_pos hi h hy hw
  · have hw : -i = doubleW x (-x) := by
      unfold P at hn
      rw [he] at hn
      have e := (Point.some.inj hn).2
      rw [hd,negY_E,← neg_mul] at e
      exact mul_right_cancel₀ hy e.symm
    have hα : alpha hi P = 0 := by rw [alpha_apply,hn,neg_add_cancel]
    change b i x 1 * (xPair (alpha hi P)).1 = a i x 1 * (xPair (alpha hi P)).2
    rw [hα,collision_neg h hy hw,zero_mul]
    exact (mul_zero _).symm
end DMM.CM
