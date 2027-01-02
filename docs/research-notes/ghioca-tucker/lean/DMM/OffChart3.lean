import DMM.OffChartData

namespace DMM.Off
open DMM.Bezout
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem identity3 : merge (padGrid 14) (total lhs c3X c3Y c3Z c3W) =
    merge (padGrid 14) (merge (constGrid n3) (total rhs c3X c3Y c3Z c3W)) := by
  rfl

end DMM.Off
