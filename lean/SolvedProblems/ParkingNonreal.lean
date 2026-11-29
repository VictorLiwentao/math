module

public import SolvedProblems.ParkingObstruction
public import SolvedProblems.ParkingTables

@[expose] public section
namespace Parking
open Polynomial Complex
noncomputable section

theorem not_split : ¬(polynomial 17).Splits := obstruction evaluated

/-- The size-17 polynomial has a genuinely nonreal conjugate pair. -/
theorem conjugate_roots : ∃ z : ℂ, z.im≠0 ∧ (polynomial 17).aeval z=0 ∧ (polynomial 17).aeval (star z)=0 :=
  complex_pair not_split

end
end Parking
