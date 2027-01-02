import DMM.RegularNormalSlice
import DMM.ConnectedCurve

/-! A regular pair at the cone vertex of the normal intersection.
The coordinates X,W are independent of the parameter. -/
noncomputable section
namespace DMM.RegularNormal
open MvPolynomial DMM.Connected
variable {K : Type*} [Field K]

lemma drop_q (K : Type*) [Field K] :
    dropCoord 0 (q (indets K)) = q (point ![(0:Four K),X 1,X 2,X 3]) := by
  simp [dropCoord,q,point,indets]

lemma double_q (K : Type*) [Field K] :
    dropCoord 3 (dropCoord 0 (q (indets K))) = q (point ![(0:Four K),X 1,X 2,0]) := by
  rw [drop_q]
  simp [dropCoord,q,point]

def normalIdeal (t : K) := Ideal.span {q (indets K), B (C t) (indets K)}

theorem first_regular [CharZero K] (t : K) : Regular (normalIdeal t) (X 0) := by
  apply coord_regular
  · rw [drop_q]; exact qne_one K
  · rw [drop_q,drop_g]; exact coprime_one t

theorem second_regular [CharZero K] (t : K) :
    Regular (normalIdeal t ⊔ Ideal.span {X 0}) (X 3) := by
  apply regular_after (by decide : (0:Fin 4) ≠ 3)
  apply coord_regular
  · rw [double_q]; exact qne K
  · rw [double_q,double_g]; exact coprime t

lemma eval_q (v : Fin 4 → K) : aeval v (q (indets K)) = q (point v) := by
  simp [q,indets,point]

lemma q_line {v : Fin 4 → K} {k : Fin 4} (hk : v k ≠ 0) (hq : q (point v) = 0) :
    lineMap v k (q (indets K)) = 0 := by
  let r : Four K := X k * C ((v k)⁻¹)
  have e : lineMap v k (q (indets K)) = r^2 * C (q (point v)) := by
    simp [q,indets,point,r,line_coordinate hk]
    ring
  rw [e,hq,map_zero,mul_zero]

lemma normal_nonempty [IsAlgClosed K] (t : K) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ aeval v (q (indets K)) = 0 ∧
      aeval v (B (C t) (indets K)) = 0 := by
  have hq : aeval (0 : Fin 4 → K) (q (indets K)) = 0 := by
    rw [eval_q]
    simp [point,q]
  have hb : aeval (0 : Fin 4 → K) (B (C t) (indets K)) = 0 := by
    rw [eval_octic]
    simp [point,B,b0]
  obtain ⟨v,hv,eq,eb,_⟩ := three_polys _ _ _ hq hb hq
  exact ⟨v,hv,eq,eb⟩

end DMM.RegularNormal
