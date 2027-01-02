import DMM.JacobianRank
import DMM.BaseFree
import DMM.JNormal1Data
import DMM.JCurve1Data
import DMM.JNormal2Data
import DMM.JCurve2Data
import DMM.JNormal3Data
import DMM.JCurve3Data
import DMM.JNormal4Data
import DMM.JCurve4Data

/-! Identify the sparse terms in the characteristic-101 certificates with
the equations on each affine chart. The multiplier grids have no role in
these evaluations. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial DMM.Bezout
variable {K : Type*} [Field K]
set_option maxHeartbeats 11000000
set_option maxRecDepth 25000

lemma eval_modulus (x y z : K) (h : (101:K) = 0) :
    form x y z [⟨101,0,0,0⟩] - form x y z [] = 0 := by
  simp [form,h]

lemma jc1g  : atPoint (0:K) 0 0 JCurve1.g = aeval ![(1:K),0,0,0] B0 := by
  rw [aeval_B0]
  simp only [B,zero_mul,add_zero]
  change form (0:K) 0 0 [⟨26,0,0,0⟩] -
    form (0:K) 0 0 [] = b0 (⟨(1:K),0,0,0⟩ : Point K)
  simp [form, b0] <;> ring

lemma jn1g  : atPoint (0:K) 0 0 JNormal1.g = aeval ![(1:K),0,0,0] B0 := by
  exact jc1g (K := K)

lemma jc2f (x : K) : atPoint x 0 0 JCurve2.f = aeval ![x,1,0,0] Fz := by
  rw [aeval_Fz]
  exact expression2Z x

lemma jc2g (x : K) : atPoint x 0 0 JCurve2.g = aeval ![x,1,0,0] B0 := by
  rw [aeval_B0]
  simp only [B,zero_mul,add_zero]
  change form x 0 0 [⟨26,8,0,0⟩,⟨10,4,0,0⟩,⟨9,3,0,0⟩,⟨6,1,0,0⟩,⟨5,0,0,0⟩] -
    form x 0 0 [⟨6,7,0,0⟩,⟨24,6,0,0⟩,⟨5,5,0,0⟩,⟨16,2,0,0⟩] = b0 (⟨x,1,0,0⟩ : Point K)
  simp [form, b0] <;> ring

lemma jn2f (x : K) : atPoint x 0 0 JNormal2.f = aeval ![x,1,0,0] Q := by
  rw [aeval_Q]
  change form x 0 0 [] -
    form x 0 0 [⟨1,0,0,0⟩] = q (⟨x,1,0,0⟩ : Point K)
  simp [form, q] <;> ring

lemma jc3f (x y : K) : atPoint x y 0 JCurve3.f = aeval ![x,y,1,0] Fz := by
  rw [aeval_Fz]
  exact expression3Z x y

lemma jc3g (x y : K) : atPoint x y 0 JCurve3.g = aeval ![x,y,1,0] B0 := by
  rw [aeval_B0]
  simp only [B,zero_mul,add_zero]
  change form x y 0 [⟨26,8,0,0⟩,⟨24,6,0,0⟩,⟨24,5,2,0⟩,⟨12,5,1,0⟩,⟨10,4,4,0⟩,⟨112,4,2,0⟩,⟨14,4,1,0⟩,⟨10,4,0,0⟩,⟨9,3,5,0⟩,⟨10,3,1,0⟩,⟨32,2,4,0⟩,⟨16,2,0,0⟩,⟨6,1,7,0⟩,⟨32,1,6,0⟩,⟨6,1,3,0⟩,⟨5,0,8,0⟩,⟨10,0,7,0⟩,⟨26,0,4,0⟩,⟨23,0,3,0⟩,⟨5,0,0,0⟩] -
    form x y 0 [⟨6,7,1,0⟩,⟨8,7,0,0⟩,⟨24,6,2,0⟩,⟨64,6,1,0⟩,⟨5,5,3,0⟩,⟨8,5,0,0⟩,⟨14,4,3,0⟩,⟨16,3,4,0⟩,⟨21,3,3,0⟩,⟨3,3,2,0⟩,⟨3,3,0,0⟩,⟨16,2,6,0⟩,⟨4,2,5,0⟩,⟨40,2,3,0⟩,⟨32,2,2,0⟩,⟨4,2,1,0⟩,⟨36,1,5,0⟩,⟨32,1,4,0⟩,⟨14,0,6,0⟩,⟨21,0,5,0⟩,⟨14,0,2,0⟩,⟨10,0,1,0⟩] = b0 (⟨x,y,1,0⟩ : Point K)
  simp [form, b0] <;> ring

lemma jn3f (x y : K) : atPoint x y 0 JNormal3.f = aeval ![x,y,1,0] Q := by
  rw [aeval_Q]
  change form x y 0 [] -
    form x y 0 [⟨1,0,2,0⟩,⟨1,0,0,0⟩] = q (⟨x,y,1,0⟩ : Point K)
  simp [form, q] <;> ring

lemma jn3g (x y : K) : atPoint x y 0 JNormal3.g = aeval ![x,y,1,0] B0 := by
  exact jc3g x y

lemma jc4f (x y z : K) : atPoint x y z JCurve4.f = aeval ![x,y,z,1] Fz := by
  rw [aeval_Fz]
  exact expression4Z x y z

lemma jc4g (x y z : K) : atPoint x y z JCurve4.g = aeval ![x,y,z,1] B0 := by
  rw [aeval_B0]
  simp only [B,zero_mul,add_zero]
  change form x y z [⟨26,8,0,0⟩,⟨25,7,0,0⟩,⟨24,6,0,2⟩,⟨540,6,0,0⟩,⟨24,5,2,1⟩,⟨120,5,2,0⟩,⟨12,5,1,2⟩,⟨40,5,1,0⟩,⟨160,5,0,2⟩,⟨21,5,0,0⟩,⟨10,4,4,0⟩,⟨47,4,3,0⟩,⟨112,4,2,2⟩,⟨14,4,1,3⟩,⟨2464,4,1,1⟩,⟨10,4,0,4⟩,⟨28,4,0,3⟩,⟨824,4,0,2⟩,⟨34,4,0,1⟩,⟨1026,4,0,0⟩,⟨9,3,5,0⟩,⟨60,3,3,1⟩,⟨36,3,2,2⟩,⟨1232,3,2,0⟩,⟨10,3,1,4⟩,⟨12,3,1,2⟩,⟨322,3,0,4⟩,⟨8,3,0,3⟩,⟨1248,3,0,2⟩,⟨28,3,0,1⟩,⟨21,3,0,0⟩,⟨32,2,4,2⟩,⟨696,2,4,0⟩,⟨40,2,3,1⟩,⟨992,2,2,2⟩,⟨24,2,1,2⟩,⟨16,2,0,6⟩,⟨20,2,0,5⟩,⟨696,2,0,4⟩,⟨24,2,0,3⟩,⟨784,2,0,2⟩,⟨40,2,0,1⟩,⟨500,2,0,0⟩,⟨6,1,7,0⟩,⟨32,1,6,1⟩,⟨63,1,6,0⟩,⟨20,1,5,0⟩,⟨6,1,3,4⟩,⟨36,1,2,2⟩,⟨120,1,2,0⟩,⟨150,1,1,5⟩,⟨44,1,1,3⟩,⟨80,1,1,1⟩,⟨40,1,1,0⟩,⟨63,1,0,6⟩,⟨242,1,0,4⟩,⟨49,1,0,3⟩,⟨160,1,0,2⟩,⟨20,1,0,1⟩,⟨23,1,0,0⟩,⟨5,0,8,0⟩,⟨10,0,7,1⟩,⟨1,0,5,0⟩,⟨26,0,4,4⟩,⟨10,0,4,1⟩,⟨6,0,4,0⟩,⟨23,0,3,5⟩,⟨32,0,3,4⟩,⟨56,0,3,3⟩,⟨1,0,3,2⟩,⟨8,0,3,0⟩,⟨36,0,2,5⟩,⟨16,0,2,4⟩,⟨40,0,2,2⟩,⟨62,0,1,3⟩,⟨96,0,1,1⟩,⟨5,0,0,8⟩,⟨7,0,0,5⟩,⟨6,0,0,4⟩,⟨5,0,0,3⟩,⟨18,0,0,2⟩,⟨24,0,0,0⟩] -
    form x y z [⟨6,7,1,0⟩,⟨8,7,0,1⟩,⟨24,6,2,0⟩,⟨64,6,1,1⟩,⟨20,6,1,0⟩,⟨40,6,0,1⟩,⟨5,5,3,0⟩,⟨80,5,1,1⟩,⟨8,5,0,3⟩,⟨14,4,3,1⟩,⟨824,4,2,0⟩,⟨150,4,1,2⟩,⟨12,4,1,0⟩,⟨16,3,4,1⟩,⟨334,3,4,0⟩,⟨21,3,3,2⟩,⟨24,3,3,0⟩,⟨3,3,2,3⟩,⟨24,3,2,1⟩,⟨4,3,1,3⟩,⟨46,3,1,0⟩,⟨3,3,0,5⟩,⟨16,2,6,0⟩,⟨4,2,5,1⟩,⟨40,2,3,3⟩,⟨8,2,3,0⟩,⟨32,2,2,4⟩,⟨20,2,2,3⟩,⟨12,2,2,1⟩,⟨784,2,2,0⟩,⟨4,2,1,5⟩,⟨80,2,1,4⟩,⟨40,2,1,3⟩,⟨2304,2,1,1⟩,⟨36,1,5,2⟩,⟨150,1,5,1⟩,⟨32,1,4,3⟩,⟨105,1,4,2⟩,⟨80,1,4,1⟩,⟨254,1,4,0⟩,⟨1,1,3,3⟩,⟨20,1,3,2⟩,⟨20,1,3,1⟩,⟨26,1,3,0⟩,⟨105,1,2,4⟩,⟨150,1,2,1⟩,⟨14,0,6,2⟩,⟨21,0,5,3⟩,⟨20,0,5,1⟩,⟨6,0,4,3⟩,⟨16,0,4,2⟩,⟨62,0,3,1⟩,⟨14,0,2,6⟩,⟨23,0,2,3⟩,⟨12,0,2,1⟩,⟨14,0,2,0⟩,⟨10,0,1,7⟩,⟨32,0,1,6⟩,⟨20,0,1,5⟩,⟨16,0,1,4⟩,⟨24,0,1,2⟩,⟨8,0,1,0⟩,⟨6,0,0,7⟩,⟨6,0,0,1⟩] = b0 (⟨x,y,z,1⟩ : Point K)
  simp [form, b0] <;> ring

lemma jn4f (x y z : K) : atPoint x y z JNormal4.f = aeval ![x,y,z,1] Q := by
  rw [aeval_Q]
  change form x y z [⟨1,1,0,0⟩] -
    form x y z [⟨1,0,2,0⟩,⟨1,0,0,2⟩] = q (⟨x,y,z,1⟩ : Point K)
  simp [form, q] <;> ring

lemma jn4g (x y z : K) : atPoint x y z JNormal4.g = aeval ![x,y,z,1] B0 := by
  exact jc4g x y z

end DMM.Specialize
