import DMM.Projective
import DMM.OffChart1
import DMM.OffChart2
import DMM.OffChart3
import DMM.OffChart4

/-! A lift of the point at zero cannot belong to the quadric. -/
namespace DMM.Off
open DMM.Bezout
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
def vanishes (p : Point K) := q p = 0 ∧ fz p = 0 ∧ b0 p = 0 ∧ fx p = 0

omit [CharZero K] in
lemma rescale_zero (p : Point K) (h : vanishes p) (a : K) : vanishes (scaled a p) := by
  have e := homogeneous (0:K) a p
  simp only [F,scaled,zero_mul,add_zero,Point.mk.injEq] at e
  have eb : b0 (scaled a p) = a^8 * b0 p := by
    cases p
    simp only [b0,scaled]
    grind only
  have eq : q (scaled a p) = a^2 * q p := by simp only [scaled,q]; ring
  exact ⟨by rw [eq,h.1,mul_zero],e.2.2.1.trans (by rw [h.2.1,mul_zero]),
    by rw [eb,h.2.2.1,mul_zero],e.1.trans (by rw [h.2.2.2,mul_zero])⟩


omit [CharZero K] in
lemma checked1X : atPoint (0:K) (0:K) (0:K) c1X = q (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1X,form,q]
  ring

omit [CharZero K] in
lemma checked1Y : atPoint (0:K) (0:K) (0:K) c1Y = fz (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1Y,form,fz]
  ring

omit [CharZero K] in
lemma checked1Z : atPoint (0:K) (0:K) (0:K) c1Z = b0 (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1Z,form,b0]
  ring

omit [CharZero K] in
lemma checked1W : atPoint (0:K) (0:K) (0:K) c1W = fx (⟨1,0,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c1W,form,fx]
  ring

theorem noPoint1 (h : vanishes (⟨1,0,0,0⟩ : Point K)) : False := by
  unfold vanishes at h
  apply cert (0:K) (0:K) (0:K) c1X c1Y c1Z c1W n1 (by unfold n1; exact Nat.succ_ne_zero _) (padGrid 9) identity1
  · rw [checked1X]; exact h.1
  · rw [checked1Y]; exact h.2.1
  · rw [checked1Z]; exact h.2.2.1
  · rw [checked1W]; exact h.2.2.2

omit [CharZero K] in
lemma checked2X (x : K) : atPoint x (0:K) (0:K) c2X = q (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2X,form,q]
  ring

omit [CharZero K] in
lemma checked2Y (x : K) : atPoint x (0:K) (0:K) c2Y = fz (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2Y,form,fz]
  ring

omit [CharZero K] in
lemma checked2Z (x : K) : atPoint x (0:K) (0:K) c2Z = b0 (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2Z,form,b0]
  ring

omit [CharZero K] in
lemma checked2W (x : K) : atPoint x (0:K) (0:K) c2W = fx (⟨x,1,0,0⟩ : Point K) := by
  unfold atPoint
  simp only [c2W,form,fx]
  ring

theorem noPoint2 (x : K) (h : vanishes (⟨x,1,0,0⟩ : Point K)) : False := by
  unfold vanishes at h
  apply cert x (0:K) (0:K) c2X c2Y c2Z c2W n2 (by unfold n2; exact Nat.succ_ne_zero _) (padGrid 10) identity2
  · rw [checked2X]; exact h.1
  · rw [checked2Y]; exact h.2.1
  · rw [checked2Z]; exact h.2.2.1
  · rw [checked2W]; exact h.2.2.2

omit [CharZero K] in
lemma checked3X (x y : K) : atPoint x y (0:K) c3X = q (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3X,form,q]
  ring

omit [CharZero K] in
lemma checked3Y (x y : K) : atPoint x y (0:K) c3Y = fz (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3Y,form,fz]
  ring

omit [CharZero K] in
lemma checked3Z (x y : K) : atPoint x y (0:K) c3Z = b0 (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3Z,form,b0]
  ring

omit [CharZero K] in
lemma checked3W (x y : K) : atPoint x y (0:K) c3W = fx (⟨x,y,1,0⟩ : Point K) := by
  unfold atPoint
  simp only [c3W,form,fx]
  ring

theorem noPoint3 (x y : K) (h : vanishes (⟨x,y,1,0⟩ : Point K)) : False := by
  unfold vanishes at h
  apply cert x y (0:K) c3X c3Y c3Z c3W n3 (by unfold n3; exact Nat.succ_ne_zero _) (padGrid 14) identity3
  · rw [checked3X]; exact h.1
  · rw [checked3Y]; exact h.2.1
  · rw [checked3Z]; exact h.2.2.1
  · rw [checked3W]; exact h.2.2.2

omit [CharZero K] in
lemma checked4X (x y z : K) : atPoint x y z c4X = q (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4X,form,q]
  ring

omit [CharZero K] in
lemma checked4Y (x y z : K) : atPoint x y z c4Y = fz (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4Y,form,fz]
  ring

omit [CharZero K] in
lemma checked4Z (x y z : K) : atPoint x y z c4Z = b0 (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4Z,form,b0]
  ring

omit [CharZero K] in
lemma checked4W (x y z : K) : atPoint x y z c4W = fx (⟨x,y,z,1⟩ : Point K) := by
  unfold atPoint
  simp only [c4W,form,fx]
  ring

theorem noPoint4 (x y z : K) (h : vanishes (⟨x,y,z,1⟩ : Point K)) : False := by
  unfold vanishes at h
  apply cert x y z c4X c4Y c4Z c4W n4 (by unfold n4; exact Nat.succ_ne_zero _) (padGrid 18) identity4
  · rw [checked4X]; exact h.1
  · rw [checked4Y]; exact h.2.1
  · rw [checked4Z]; exact h.2.2.1
  · rw [checked4W]; exact h.2.2.2


theorem origin_only (x y z w : K)
    (h : vanishes (⟨x,y,z,w⟩ : Point K)) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have rescale (a : K) : vanishes (⟨a*x,a*y,a*z,a*w⟩ : Point K) := rescale_zero _ h a
  by_cases hw : w = 0
  · subst w
    by_cases hz : z = 0
    · subst z
      by_cases hy : y = 0
      · subst y
        by_cases hx : x = 0
        · exact ⟨hx,rfl,rfl,rfl⟩
        · exact (noPoint1 (K := K) (by simpa only [inv_mul_cancel₀ hx,mul_zero] using rescale x⁻¹)).elim
      · exact (noPoint2 (y⁻¹*x) (by simpa only [inv_mul_cancel₀ hy,mul_zero] using rescale y⁻¹)).elim
    · exact (noPoint3 (z⁻¹*x) (z⁻¹*y) (by simpa only [inv_mul_cancel₀ hz,mul_zero] using rescale z⁻¹)).elim
  · exact (noPoint4 (w⁻¹*x) (w⁻¹*y) (w⁻¹*z) (by simpa only [inv_mul_cancel₀ hw] using rescale w⁻¹)).elim

end DMM.Off

namespace DMM
theorem off_certificate {K : Type*} [Field K] [CharZero K] (v : Fin 4 → K) (hv : v ≠ 0)
    (hq : q (point v) = 0) (hz : fz (point v) = 0) (hb : b0 (point v) = 0)
    (hx : fx (point v) = 0) : False := by
  obtain ⟨a,b,c,d⟩ := Off.origin_only (v 0) (v 1) (v 2) (v 3) ⟨hq,hz,hb,hx⟩
  apply hv
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
end DMM
