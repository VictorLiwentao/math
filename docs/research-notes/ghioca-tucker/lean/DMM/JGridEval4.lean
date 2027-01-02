import DMM.JGrid4
import DMM.JacobianDerivValues

/-! Evaluate the sparse partial derivatives on the normalized projective chart. -/
namespace DMM.JGrid4
open DMM.Bezout
set_option maxHeartbeats 9500000
set_option maxRecDepth 20000
variable {K : Type*} [Field K] (x y z : K)

lemma eval_Q0 : atPoint x y z Q0 = Specialize.dQ0 ![x,y,z,1] := by
  simp [atPoint, Q0, form, Specialize.dQ0]

lemma eval_Q1 : atPoint x y z Q1 = Specialize.dQ1 ![x,y,z,1] := by
  simp [atPoint, Q1, form, Specialize.dQ1]

lemma eval_Q2 : atPoint x y z Q2 = Specialize.dQ2 ![x,y,z,1] := by
  simp [atPoint, Q2, form, Specialize.dQ2]

lemma eval_Q3 : atPoint x y z Q3 = Specialize.dQ3 ![x,y,z,1] := by
  simp [atPoint, Q3, form, Specialize.dQ3]

lemma eval_F0 : atPoint x y z F0 = Specialize.dF0 ![x,y,z,1] := by
  simp [atPoint, F0, form, Specialize.dF0]
  ring

lemma eval_F1 : atPoint x y z F1 = Specialize.dF1 ![x,y,z,1] := by
  simp [atPoint, F1, form, Specialize.dF1]
  ring

lemma eval_F2 : atPoint x y z F2 = Specialize.dF2 ![x,y,z,1] := by
  simp [atPoint, F2, form, Specialize.dF2]
  ring

lemma eval_F3 : atPoint x y z F3 = Specialize.dF3 ![x,y,z,1] := by
  simp [atPoint, F3, form, Specialize.dF3]
  ring

lemma eval_B0 : atPoint x y z B0 = Specialize.dB0 ![x,y,z,1] := by
  simp [atPoint, B0, form, Specialize.dB0]
  ring

lemma eval_B1 : atPoint x y z B1 = Specialize.dB1 ![x,y,z,1] := by
  simp [atPoint, B1, form, Specialize.dB1]
  ring

lemma eval_B2 : atPoint x y z B2 = Specialize.dB2 ![x,y,z,1] := by
  simp [atPoint, B2, form, Specialize.dB2]
  ring

lemma eval_B3 : atPoint x y z B3 = Specialize.dB3 ![x,y,z,1] := by
  simp [atPoint, B3, form, Specialize.dB3]
  ring

end DMM.JGrid4
