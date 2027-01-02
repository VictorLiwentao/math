import DMM.Torsion
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The complex multiplication curve and its endomorphisms.
All computations work over any characteristic-zero field containing i. -/
noncomputable section
namespace DMM.CM
open WeierstrassCurve WeierstrassCurve.Affine

def E (K : Type*) [Field K] : WeierstrassCurve.Affine K := ⟨0,0,0,-1,0⟩
abbrev EP (K : Type*) [Field K] := (E K).Point

variable {K : Type*} [Field K] [CharZero K]

instance ee : (E K).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [E,Δ,b₂,b₄,b₆,b₈]

lemma eqn (x y : K) : (E K).Nonsingular x y ↔ y^2 = x^3-x := by
  rw [← equation_iff_nonsingular,equation_iff]
  simp [E,sub_eq_add_neg]

omit [CharZero K] in
lemma negY_E (x y : K) : (E K).negY x y = -y := by simp [E,negY]

variable {i : K} (hi : i^2 = -1)

lemma multI_valid {i x y : K} (h : i^2 = -1) (hxy : (E K).Nonsingular x y) :
    (E K).Nonsingular (-x) (i*y) := by
  rw [eqn,mul_pow,h,(eqn _ _).mp hxy]
  ring

def rot (hi : i^2 = -1) : EP K → EP K
  | .zero => .zero
  | .some x y h => .some (-x) (i*y) (multI_valid hi h)

lemma rot_sq (hi : i^2 = -1) (P : EP K) : rot hi (rot hi P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [rot,WeierstrassCurve.Affine.Point.neg_some,
      negY_E,neg_neg,← mul_assoc,← sq,hi,neg_one_mul]

variable [DecidableEq K]

omit [CharZero K] in
lemma slope_rot (hi : i^2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (E K).slope (-x₁) (-x₂) (i*y₁) (i*y₂) = -i * (E K).slope x₁ x₂ y₁ y₂ := by
  have h : i ≠ 0 := by intro e; rw [e] at hi; simp at hi
  by_cases hx : x₁ = x₂
  · subst x₂
    by_cases hy : y₁ = (E K).negY x₁ y₂
    · have hy' : i*y₁ = (E K).negY (-x₁) (i*y₂) := by rw [hy,negY_E,negY_E,mul_neg]
      rw [slope_of_Y_eq rfl hy,slope_of_Y_eq rfl hy',mul_zero]
    · have hy' : i*y₁ ≠ (E K).negY (-x₁) (i*y₂) := by
        rw [negY_E,← mul_neg]
        exact fun e => hy (by rw [negY_E]; exact mul_left_cancel₀ h e)
      rw [slope_of_Y_ne rfl hy,slope_of_Y_ne rfl hy']
      simp only [negY,E,zero_mul,mul_zero,add_zero,sub_zero,neg_sq,sub_neg_eq_add,← mul_add]
      rw [div_mul_eq_div_div,← mul_div_assoc]
      have ei : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg,← sq,hi,neg_neg])
      rw [div_eq_mul_inv _ i,ei,mul_comm]
  · rw [slope_of_X_ne hx,slope_of_X_ne (fun h => hx (neg_inj.mp h))]
    rw [← mul_sub,show -x₁ - -x₂ = -(x₁ - x₂) by ring,div_neg,mul_div_assoc,neg_mul]

lemma rot_add (hi : i^2 = -1) (P Q : EP K) : rot hi (P+Q) = rot hi P + rot hi Q := by
  cases P with
  | zero => rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some s t k =>
      have ni : i ≠ 0 := by intro e; rw [e] at hi; simp at hi
      by_cases hv : x = s ∧ y = (E K).negY s t
      · have hv' : i*y = (E K).negY (-s) (i*t) := by rw [hv.2,negY_E,negY_E,mul_neg]
        rw [Point.add_of_Y_eq hv.1 hv.2]
        simp only [rot]
        rw [Point.add_of_Y_eq (congrArg Neg.neg hv.1) hv']
        rfl
      · have hv' : ¬(-x = -s ∧ i*y = (E K).negY (-s) (i*t)) := by
          rw [negY_E,← mul_neg,neg_inj,mul_right_inj' ni,← negY_E s t]
          exact hv
        rw [Point.add_some hv]
        simp only [rot,Point.add_some hv',Point.some.injEq]
        rw [slope_rot hi]
        simp only [addY,negY,negAddY,addX,E,zero_mul,add_zero,sub_zero,mul_pow,neg_sq,hi]
        constructor <;> ring

def I (hi : i^2 = -1) : EP K →+ EP K where
  toFun := rot hi
  map_zero' := rfl
  map_add' := rot_add hi

/-- The endomorphism [2+i]. Replacing i with −i gives its conjugate. -/
def alpha (hi : i^2 = -1) : EP K →+ EP K :=
  AddMonoidHom.id _ + AddMonoidHom.id _ + I hi

lemma alpha_apply (hi : i^2 = -1) (P : EP K) :
    alpha hi P = P + P + rot hi P := rfl
end DMM.CM
