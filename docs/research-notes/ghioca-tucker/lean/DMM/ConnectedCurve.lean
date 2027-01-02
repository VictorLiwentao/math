import DMM.ConnectedSyzygy
import DMM.RegularSliceOne

/-! The same regular sequence works on every member of the pencil. -/
noncomputable section
namespace DMM.Connected
open MvPolynomial
variable {K : Type*} [Field K]
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

lemma drop_f (K : Type*) [Field K] :
    dropCoord 0 (fz (indets K)) = fz (point ![(0:Four K),X 1,X 2,X 3]) := by
  simp [dropCoord,fz,point,indets]

lemma drop_g (t : K) :
    dropCoord 0 (B (C t) (indets K)) = B (C t) (point ![0,X 1,X 2,X 3]) := by
  simp [dropCoord,B,b0,fx,point,indets,algebraMap_eq]

lemma double_f (K : Type*) [Field K] :
    dropCoord 3 (dropCoord 0 (fz (indets K))) = fz (point ![(0:Four K),X 1,X 2,0]) := by
  rw [drop_f]
  simp [dropCoord,fz,point]

lemma double_g (t : K) :
    dropCoord 3 (dropCoord 0 (B (C t) (indets K))) = B (C t) (point ![0,X 1,X 2,0]) := by
  rw [drop_g]
  simp [dropCoord,B,b0,point]

def ideal (t : K) := Ideal.span {fz (indets K), B (C t) (indets K)}

theorem first_regular [CharZero K] (t : K) : Regular (ideal t) (X 0) := by
  apply coord_regular
  · rw [drop_f]; exact RegularSlice.fne_one K
  · rw [drop_f,drop_g]; exact RegularSlice.coprime_one t

theorem second_regular [CharZero K] (t : K) :
    Regular (ideal t ⊔ Ideal.span {X 0}) (X 3) := by
  apply regular_after (by decide : (0:Fin 4) ≠ 3)
  apply coord_regular
  · rw [double_f]; exact RegularSlice.fne K
  · rw [double_f,double_g]; exact RegularSlice.coprime t

end DMM.Connected
