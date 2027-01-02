import DMM.OffChartData

namespace DMM.Off
open DMM.Bezout
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem identity2 : merge (padGrid 10) (total lhs c2X c2Y c2Z c2W) =
    merge (padGrid 10) (merge (constGrid n2) (total rhs c2X c2Y c2Z c2W)) := by
  rfl

end DMM.Off
