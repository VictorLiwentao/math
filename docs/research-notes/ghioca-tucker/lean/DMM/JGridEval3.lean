import DMM.JGrid3
import DMM.JacobianDerivValues

/-! Evaluate the sparse partial derivatives on the normalized projective chart. -/
namespace DMM.JGrid3
open DMM.Bezout
set_option maxHeartbeats 9500000
set_option maxRecDepth 20000
variable {K : Type*} [Field K] (x y : K)

lemma eval_Q0 : atPoint x y 0 Q0 = Specialize.dQ0 ![x,y,1,0] := by
  simp [atPoint, Q0, form, Specialize.dQ0]

lemma eval_Q1 : atPoint x y 0 Q1 = Specialize.dQ1 ![x,y,1,0] := by
  simp [atPoint, Q1, form, Specialize.dQ1]

lemma eval_F0 : atPoint x y 0 F0 = Specialize.dF0 ![x,y,1,0] := by
  simp [atPoint, F0, form, Specialize.dF0]
  ring

lemma eval_F1 : atPoint x y 0 F1 = Specialize.dF1 ![x,y,1,0] := by
  simp [atPoint, F1, form, Specialize.dF1]
  ring

lemma eval_B0 : atPoint x y 0 B0 = Specialize.dB0 ![x,y,1,0] := by
  simp [atPoint, B0, form, Specialize.dB0]
  ring

lemma eval_B1 : atPoint x y 0 B1 = Specialize.dB1 ![x,y,1,0] := by
  simp [atPoint, B1, form, Specialize.dB1]
  ring

end DMM.JGrid3
