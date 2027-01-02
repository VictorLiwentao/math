import DMM.JApplyValues
import DMM.JNormal1Id
import DMM.JCurve1Id
import DMM.JNormal2Id
import DMM.JCurve2Id
import DMM.JNormal3Id
import DMM.JCurve3Id
import DMM.JNormal4Id
import DMM.JCurve4Id

/-! For each characteristic-101 chart, combine the certified unit identity
with the values of its generators. The determinant evaluations needed in
the two larger charts are passed separately. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial DMM.Bezout
variable {K : Type*} [Field K]
set_option maxHeartbeats 11000000
set_option maxRecDepth 25000

theorem normal_chart1 (hp : (101:K) = 0)
    (h : ∀ p ∈ J Q, aeval ![(1:K),0,0,0] p = 0) : False := by
  apply checked_impossible (0:K) 0 0 JNormal1.constant_one
  intro p hmem
  simp only [JNormal1.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact (jn1g (K := K)).trans (h _ (Or.inr (Or.inl rfl)))
  · exact eval_modulus (0:K) 0 0 hp

theorem curve_chart1 (hp : (101:K) = 0)
    (h : ∀ p ∈ J Fz, aeval ![(1:K),0,0,0] p = 0) : False := by
  apply checked_impossible (0:K) 0 0 JCurve1.constant_one
  intro p hmem
  simp only [JCurve1.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact (jc1g (K := K)).trans (h _ (Or.inr (Or.inl rfl)))
  · exact eval_modulus (0:K) 0 0 hp

theorem normal_chart2 (hp : (101:K) = 0) (x : K)
    (h : ∀ p ∈ J Q, aeval ![x,1,0,0] p = 0) : False := by
  apply checked_impossible x 0 0 JNormal2.constant_one
  intro p hmem
  simp only [JNormal2.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact (jn2f x).trans (h _ (Or.inl rfl))
  · exact eval_modulus x 0 0 hp

theorem curve_chart2 (hp : (101:K) = 0) (x : K)
    (h : ∀ p ∈ J Fz, aeval ![x,1,0,0] p = 0) : False := by
  apply checked_impossible x 0 0 JCurve2.constant_one
  intro p hmem
  simp only [JCurve2.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (jc2f x).trans (h _ (Or.inl rfl))
  · exact (jc2g x).trans (h _ (Or.inr (Or.inl rfl)))
  · exact eval_modulus x 0 0 hp

theorem normal_chart3 (hp : (101:K) = 0) (x y : K)
    (ed01 : atPoint x y 0 JNormal3.d01 = aeval ![x,y,1,0] (minor Q 0 1))
    (h : ∀ p ∈ J Q, aeval ![x,y,1,0] p = 0) : False := by
  apply checked_impossible x y 0 JNormal3.constant_one
  intro p hmem
  simp only [JNormal3.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (jn3f x y).trans (h _ (Or.inl rfl))
  · exact (jn3g x y).trans (h _ (Or.inr (Or.inl rfl)))
  · exact ed01.trans (h _ (Or.inr (Or.inr ⟨0,1,rfl⟩)))
  · exact eval_modulus x y 0 hp

theorem curve_chart3 (hp : (101:K) = 0) (x y : K)
    (ed01 : atPoint x y 0 JCurve3.d01 = aeval ![x,y,1,0] (minor Fz 0 1))
    (h : ∀ p ∈ J Fz, aeval ![x,y,1,0] p = 0) : False := by
  apply checked_impossible x y 0 JCurve3.constant_one
  intro p hmem
  simp only [JCurve3.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (jc3f x y).trans (h _ (Or.inl rfl))
  · exact (jc3g x y).trans (h _ (Or.inr (Or.inl rfl)))
  · exact ed01.trans (h _ (Or.inr (Or.inr ⟨0,1,rfl⟩)))
  · exact eval_modulus x y 0 hp

theorem normal_chart4 (hp : (101:K) = 0) (x y z : K)
    (ed01 : atPoint x y z JNormal4.d01 = aeval ![x,y,z,1] (minor Q 0 1))
    (ed02 : atPoint x y z JNormal4.d02 = aeval ![x,y,z,1] (minor Q 0 2))
    (ed03 : atPoint x y z JNormal4.d03 = aeval ![x,y,z,1] (minor Q 0 3))
    (ed13 : atPoint x y z JNormal4.d13 = aeval ![x,y,z,1] (minor Q 1 3))
    (h : ∀ p ∈ J Q, aeval ![x,y,z,1] p = 0) : False := by
  apply Packing.packed_impossible x y z JNormal4.constant_one
  intro p hmem
  simp only [JNormal4.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jn4f x y z).trans (h _ (Or.inl rfl))
  · exact (jn4g x y z).trans (h _ (Or.inr (Or.inl rfl)))
  · exact ed01.trans (h _ (Or.inr (Or.inr ⟨0,1,rfl⟩)))
  · exact ed02.trans (h _ (Or.inr (Or.inr ⟨0,2,rfl⟩)))
  · exact ed03.trans (h _ (Or.inr (Or.inr ⟨0,3,rfl⟩)))
  · exact ed13.trans (h _ (Or.inr (Or.inr ⟨1,3,rfl⟩)))
  · exact eval_modulus x y z hp

theorem curve_chart4 (hp : (101:K) = 0) (x y z : K)
    (ed01 : atPoint x y z JCurve4.d01 = aeval ![x,y,z,1] (minor Fz 0 1))
    (ed02 : atPoint x y z JCurve4.d02 = aeval ![x,y,z,1] (minor Fz 0 2))
    (ed03 : atPoint x y z JCurve4.d03 = aeval ![x,y,z,1] (minor Fz 0 3))
    (ed12 : atPoint x y z JCurve4.d12 = aeval ![x,y,z,1] (minor Fz 1 2))
    (h : ∀ p ∈ J Fz, aeval ![x,y,z,1] p = 0) : False := by
  apply Packing.packed_impossible x y z JCurve4.constant_one
  intro p hmem
  simp only [JCurve4.witness, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jc4f x y z).trans (h _ (Or.inl rfl))
  · exact (jc4g x y z).trans (h _ (Or.inr (Or.inl rfl)))
  · exact ed01.trans (h _ (Or.inr (Or.inr ⟨0,1,rfl⟩)))
  · exact ed02.trans (h _ (Or.inr (Or.inr ⟨0,2,rfl⟩)))
  · exact ed03.trans (h _ (Or.inr (Or.inr ⟨0,3,rfl⟩)))
  · exact ed12.trans (h _ (Or.inr (Or.inr ⟨1,2,rfl⟩)))
  · exact eval_modulus x y z hp

end DMM.Specialize
