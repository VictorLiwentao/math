import DMM.JGridEval3
import DMM.JacobianDeriv

/-! Relate the sparse chart determinants to the formal Jacobian minors. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial DMM.Bezout
variable {K : Type*} [Field K]
set_option maxHeartbeats 11000000
set_option maxRecDepth 25000

lemma jn3d01 (x y : K) :
    atPoint x y 0 JNormal3.d01 = aeval ![x,y,1,0] (minor Q 0 1) := by
  rw [det_val x y 0 JGrid3.Q01, JGrid3.eval_Q0, JGrid3.eval_B1,
    JGrid3.eval_Q1, JGrid3.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dQ0, eval_dB1, eval_dQ1, eval_dB0]

lemma jc3d01 (x y : K) :
    atPoint x y 0 JCurve3.d01 = aeval ![x,y,1,0] (minor Fz 0 1) := by
  rw [det_val x y 0 JGrid3.F01, JGrid3.eval_F0, JGrid3.eval_B1,
    JGrid3.eval_F1, JGrid3.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dF0, eval_dB1, eval_dF1, eval_dB0]

end DMM.Specialize
