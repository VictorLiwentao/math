import DMM.OffChartData

namespace DMM.Off
open DMM.Bezout
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem identity1 : merge (padGrid 9) (total lhs c1X c1Y c1Z c1W) =
    merge (padGrid 9) (merge (constGrid n1) (total rhs c1X c1Y c1Z c1W)) := by
  rfl

end DMM.Off
