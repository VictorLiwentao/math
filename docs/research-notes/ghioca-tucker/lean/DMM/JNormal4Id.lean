import DMM.JNormal4Data
import DMM.Packed

/-! The first six comparisons guarantee no carries in the three radix
positions. The final equality therefore checks the entire identity. -/
namespace DMM.JNormal4
set_option maxHeartbeats 150000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 50000

theorem constant_one : Packing.Packed (2^41300) (2^1430) (2^48) witness := by
  unfold Packing.Packed
  exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
         of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, rfl⟩
end DMM.JNormal4
