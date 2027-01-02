import DMM.EllipticCurve

/-! Affine charts for doubling and for adding the rotated point. -/
noncomputable section
namespace DMM.CM
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K]

def doubleX (x : K) := (x^2+1)^2 / (4*(x^3-x))
def doubleW (x d : K) := (3*x^2-1)*(x-d)/(2*(x^3-x))-1

variable [DecidableEq K]

lemma doubleXY {x y : K} (h : (E K).Nonsingular x y) (hy : y ≠ 0) :
    ∃ h' : (E K).Nonsingular (doubleX x) (doubleW x (doubleX x)*y),
      Point.some x y h + Point.some x y h = Point.some _ _ h' := by
  have hn : y ≠ (E K).negY x y := by
    rw [negY_E]
    intro e
    apply hy
    linear_combination e/2
  have he : y^2 = x^3-x := (eqn x y).mp h
  let l := (E K).slope x x y y
  have hl : l = (3*x^2-1)/(2*y) := by
    unfold l
    rw [slope_of_Y_ne rfl hn,negY_E]
    simp [E,sub_eq_add_neg,two_mul]
  have hx : (E K).addX x x l = doubleX x := by
    rw [hl,doubleX,← he]
    simp only [addX,E,zero_mul,add_zero,sub_zero]
    field_simp
    grind only
  have hw : (E K).addY x x y l = doubleW x (doubleX x)*y := by
    rw [addY,negY_E,negAddY,hx,hl,doubleW,← he]
    field_simp
    ring
  have h' : (E K).Nonsingular (doubleX x) (doubleW x (doubleX x)*y) := by
    rw [← hw,← hx]
    exact nonsingular_add h h (fun e => hn e.2)
  refine ⟨h',?_⟩
  rw [Point.add_self_of_Y_ne hn,Point.some.injEq]
  exact ⟨hx,hw⟩

lemma rot_addX_generic {i x y d w : K} (hi : i^2 = -1)
    (h : (E K).Nonsingular x y) (hy : y ≠ 0) (hne : d ≠ -x)
    (hd : d = doubleX x) (hw : w = doubleW x d) :
    b i x 1 * (E K).addX d (-x) ((E K).slope d (-x) (w*y) (i*y)) = a i x 1 := by
  have he : y^2 = x^3-x := (eqn x y).mp h
  have hn : x^3-x ≠ 0 := he ▸ pow_ne_zero 2 hy
  have hl := lattes_add hi x d w hn (by rwa [← sub_neg_eq_add,sub_ne_zero]) hd hw
  rw [slope_of_X_ne hne,← sub_mul,sub_neg_eq_add]
  simp only [addX,E,zero_mul,add_zero,sub_zero,div_pow,mul_pow,he,sub_neg_eq_add]
  rw [mul_comm ((w-i)^2)]
  exact hl
end DMM.CM
