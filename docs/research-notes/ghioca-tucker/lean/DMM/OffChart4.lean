import DMM.OffChartData

namespace DMM.Off
open DMM.Bezout
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem identity4 : merge (padGrid 18) (total lhs c4X c4Y c4Z c4W) =
    merge (padGrid 18) (merge (constGrid n4) (total rhs c4X c4Y c4Z c4W)) := by
  rfl

end DMM.Off
