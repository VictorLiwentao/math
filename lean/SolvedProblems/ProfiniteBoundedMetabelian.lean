module

public import SolvedProblems.ProfiniteContinuousInterpretation

@[expose] public section
namespace ProfiniteGraph
/-- Both identities are evaluated in the group of all coherent paths. -/
def BoundedMetabelian (T : Tower) :=
  (∀g : T.limit,g^30=1) ∧ ∀g h u v : T.limit,Commute (g*h*g⁻¹*h⁻¹) (u*v*u⁻¹*v⁻¹)

end ProfiniteGraph
