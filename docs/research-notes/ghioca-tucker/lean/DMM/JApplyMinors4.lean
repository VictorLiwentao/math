import DMM.JGridEval4
import DMM.JacobianDeriv

/-! Relate the sparse chart determinants to the formal Jacobian minors. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial DMM.Bezout
variable {K : Type*} [Field K]
set_option maxHeartbeats 11000000
set_option maxRecDepth 25000

lemma jn4d01 (x y z : K) :
    atPoint x y z JNormal4.d01 = aeval ![x,y,z,1] (minor Q 0 1) := by
  rw [det_val x y z JGrid4.Q01, JGrid4.eval_Q0, JGrid4.eval_B1,
    JGrid4.eval_Q1, JGrid4.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dQ0, eval_dB1, eval_dQ1, eval_dB0]

lemma jn4d02 (x y z : K) :
    atPoint x y z JNormal4.d02 = aeval ![x,y,z,1] (minor Q 0 2) := by
  rw [det_val x y z JGrid4.Q02, JGrid4.eval_Q0, JGrid4.eval_B2,
    JGrid4.eval_Q2, JGrid4.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dQ0, eval_dB2, eval_dQ2, eval_dB0]

lemma jn4d03 (x y z : K) :
    atPoint x y z JNormal4.d03 = aeval ![x,y,z,1] (minor Q 0 3) := by
  rw [det_val x y z JGrid4.Q03, JGrid4.eval_Q0, JGrid4.eval_B3,
    JGrid4.eval_Q3, JGrid4.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dQ0, eval_dB3, eval_dQ3, eval_dB0]

lemma jn4d13 (x y z : K) :
    atPoint x y z JNormal4.d13 = aeval ![x,y,z,1] (minor Q 1 3) := by
  rw [det_val x y z JGrid4.Q13, JGrid4.eval_Q1, JGrid4.eval_B3,
    JGrid4.eval_Q3, JGrid4.eval_B1, minor, map_sub, map_mul, map_mul,
    eval_dQ1, eval_dB3, eval_dQ3, eval_dB1]

lemma jc4d01 (x y z : K) :
    atPoint x y z JCurve4.d01 = aeval ![x,y,z,1] (minor Fz 0 1) := by
  rw [det_val x y z JGrid4.F01, JGrid4.eval_F0, JGrid4.eval_B1,
    JGrid4.eval_F1, JGrid4.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dF0, eval_dB1, eval_dF1, eval_dB0]

lemma jc4d02 (x y z : K) :
    atPoint x y z JCurve4.d02 = aeval ![x,y,z,1] (minor Fz 0 2) := by
  rw [det_val x y z JGrid4.F02, JGrid4.eval_F0, JGrid4.eval_B2,
    JGrid4.eval_F2, JGrid4.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dF0, eval_dB2, eval_dF2, eval_dB0]

lemma jc4d03 (x y z : K) :
    atPoint x y z JCurve4.d03 = aeval ![x,y,z,1] (minor Fz 0 3) := by
  rw [det_val x y z JGrid4.F03, JGrid4.eval_F0, JGrid4.eval_B3,
    JGrid4.eval_F3, JGrid4.eval_B0, minor, map_sub, map_mul, map_mul,
    eval_dF0, eval_dB3, eval_dF3, eval_dB0]

lemma jc4d12 (x y z : K) :
    atPoint x y z JCurve4.d12 = aeval ![x,y,z,1] (minor Fz 1 2) := by
  rw [det_val x y z JGrid4.F12, JGrid4.eval_F1, JGrid4.eval_B2,
    JGrid4.eval_F2, JGrid4.eval_B1, minor, map_sub, map_mul, map_mul,
    eval_dF1, eval_dB2, eval_dF2, eval_dB1]

end DMM.Specialize
