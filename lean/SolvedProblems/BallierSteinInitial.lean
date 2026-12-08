module
public import SolvedProblems.BallierSteinTower
public import SolvedProblems.BallierSteinGrowthTables
@[expose] public section
namespace BallierStein.Tower

/-- The executable first stage, with cyclic base of order two, trivial edge
subgroups and the nonidentity base element as the first mark. -/
def initialTable : Growth.Table.{0} where
  toStage := first
  enumK := (inferInstance : FinEnum (Fin 2))
  decC k := (inferInstance : DecidableEq (Fin 2)) k (0 : Fin 2)
  decD k := (inferInstance : DecidableEq (Fin 2)) k (0 : Fin 2)
  a := firstA

theorem initialTable_onto : Function.Surjective (marks initialTable.toStage initialTable.a) :=
  first_onto

end BallierStein.Tower
