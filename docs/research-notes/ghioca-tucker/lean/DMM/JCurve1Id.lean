import DMM.JCurve1Data

namespace DMM.JCurve1
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
theorem constant_one : Bezout.Checked 9 witness := by rfl
end DMM.JCurve1
