import DMM.Projective
import DMM.Chart1
import DMM.Chart2
import DMM.Chart3
import DMM.Chart4

/-! Base-point freeness in every characteristic-zero field, with no rank hypotheses. -/
namespace DMM
open Bezout
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000

omit [CharZero K] in
lemma expression1X : atPoint (0:K) (0:K) (0:K) c1X = fx (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1X,form,fx]
  ring

omit [CharZero K] in
lemma expression1Y : atPoint (0:K) (0:K) (0:K) c1Y = fy (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1Y,form,fy]
  ring

omit [CharZero K] in
lemma expression1Z : atPoint (0:K) (0:K) (0:K) c1Z = fz (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1Z,form,fz]
  ring

omit [CharZero K] in
lemma expression1W : atPoint (0:K) (0:K) (0:K) c1W = fw (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1W,form,fw]
  ring

theorem noChart1 (h : F (0:K) ⟨1,0,0,0⟩ = ⟨0,0,0,0⟩) : False := by
  simp only [F,zero_mul,add_zero,Point.mk.injEq] at h
  apply cert (0:K) (0:K) (0:K) c1X c1Y c1Z c1W n1 (by unfold n1; exact Nat.succ_ne_zero _) (padGrid 6) identity1
  · rw [expression1X]; exact h.1
  · rw [expression1Y]; exact h.2.1
  · rw [expression1Z]; exact h.2.2.1
  · rw [expression1W]; exact h.2.2.2

omit [CharZero K] in
lemma expression2X (x : K) : atPoint x (0:K) (0:K) c2X = fx (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2X,form,fx]
  ring

omit [CharZero K] in
lemma expression2Y (x : K) : atPoint x (0:K) (0:K) c2Y = fy (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2Y,form,fy]
  ring

omit [CharZero K] in
lemma expression2Z (x : K) : atPoint x (0:K) (0:K) c2Z = fz (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2Z,form,fz]
  ring

omit [CharZero K] in
lemma expression2W (x : K) : atPoint x (0:K) (0:K) c2W = fw (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2W,form,fw]
  ring

theorem noChart2 (x : K) (h : F (0:K) ⟨x,1,0,0⟩ = ⟨0,0,0,0⟩) : False := by
  simp only [F,zero_mul,add_zero,Point.mk.injEq] at h
  apply cert x (0:K) (0:K) c2X c2Y c2Z c2W n2 (by unfold n2; exact Nat.succ_ne_zero _) (padGrid 10) identity2
  · rw [expression2X]; exact h.1
  · rw [expression2Y]; exact h.2.1
  · rw [expression2Z]; exact h.2.2.1
  · rw [expression2W]; exact h.2.2.2

omit [CharZero K] in
lemma expression3X (x y : K) : atPoint x y (0:K) c3X = fx (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3X,form,fx]
  ring

omit [CharZero K] in
lemma expression3Y (x y : K) : atPoint x y (0:K) c3Y = fy (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3Y,form,fy]
  ring

omit [CharZero K] in
lemma expression3Z (x y : K) : atPoint x y (0:K) c3Z = fz (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3Z,form,fz]
  ring

omit [CharZero K] in
lemma expression3W (x y : K) : atPoint x y (0:K) c3W = fw (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3W,form,fw]
  ring

theorem noChart3 (x y : K) (h : F (0:K) ⟨x,y,1,0⟩ = ⟨0,0,0,0⟩) : False := by
  simp only [F,zero_mul,add_zero,Point.mk.injEq] at h
  apply cert x y (0:K) c3X c3Y c3Z c3W n3 (by unfold n3; exact Nat.succ_ne_zero _) (padGrid 14) identity3
  · rw [expression3X]; exact h.1
  · rw [expression3Y]; exact h.2.1
  · rw [expression3Z]; exact h.2.2.1
  · rw [expression3W]; exact h.2.2.2

omit [CharZero K] in
lemma expression4X (x y z : K) : atPoint x y z c4X = fx (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4X,form,fx]
  ring

omit [CharZero K] in
lemma expression4Y (x y z : K) : atPoint x y z c4Y = fy (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4Y,form,fy]
  ring

omit [CharZero K] in
lemma expression4Z (x y z : K) : atPoint x y z c4Z = fz (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4Z,form,fz]
  ring

omit [CharZero K] in
lemma expression4W (x y z : K) : atPoint x y z c4W = fw (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4W,form,fw]
  ring

theorem noChart4 (x y z : K) (h : F (0:K) ⟨x,y,z,1⟩ = ⟨0,0,0,0⟩) : False := by
  simp only [F,zero_mul,add_zero,Point.mk.injEq] at h
  apply cert x y z c4X c4Y c4Z c4W n4 (by unfold n4; exact Nat.succ_ne_zero _) (padGrid 18) identity4
  · rw [expression4X]; exact h.1
  · rw [expression4Y]; exact h.2.1
  · rw [expression4Z]; exact h.2.2.1
  · rw [expression4W]; exact h.2.2.2


theorem origin_only (x y z w : K)
    (h : F (0:K) ⟨x,y,z,w⟩ = ⟨0,0,0,0⟩) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have rescale (a : K) : F 0 ⟨a*x,a*y,a*z,a*w⟩ = ⟨0,0,0,0⟩ := by
    change F 0 (scaled a ⟨x,y,z,w⟩) = _
    rw [homogeneous,h]
    simp [scaled]
  by_cases hw : w = 0
  · subst w
    by_cases hz : z = 0
    · subst z
      by_cases hy : y = 0
      · subst y
        by_cases hx : x = 0
        · exact ⟨hx,rfl,rfl,rfl⟩
        · exact (noChart1 (K := K) (by simpa only [inv_mul_cancel₀ hx,mul_zero] using rescale x⁻¹)).elim
      · exact (noChart2 (y⁻¹*x) (by simpa only [inv_mul_cancel₀ hy,mul_zero] using rescale y⁻¹)).elim
    · exact (noChart3 (z⁻¹*x) (z⁻¹*y) (by simpa only [inv_mul_cancel₀ hz,mul_zero] using rescale z⁻¹)).elim
  · exact (noChart4 (w⁻¹*x) (w⁻¹*y) (w⁻¹*z) (by simpa only [inv_mul_cancel₀ hw] using rescale w⁻¹)).elim

/-- The specified quintic at parameter zero defines an actual projective point map. -/
theorem basefree_zero (K : Type*) [Field K] [CharZero K] : BaseFree (0 : K) := by
  intro v hv hz
  have e : F (0:K) ⟨v 0,v 1,v 2,v 3⟩ = ⟨0,0,0,0⟩ :=
    (point_cone 0 v).symm.trans (congrArg point hz)
  obtain ⟨a,b,c,d⟩ := origin_only _ _ _ _ e
  apply hv
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

def explicitMap (K : Type*) [Field K] [CharZero K] := projectiveMap 0 (basefree_zero K)
end DMM
