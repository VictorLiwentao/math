module
public import SolvedProblems.BallierSteinSearch
public import SolvedProblems.BallierSteinGrowthTables
@[expose] public section
namespace BallierStein.Search

/-- Install the certified multiplication table as a group. Its operations are
the finite search output, so later tower stages can compute with this group. -/
@[instance_reducible] def tableGroup {K A : Type} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
    {C D : Subgroup K} {θ : C ≃* D} {inside : (K → A) → Prop} {edge : A → A → Prop}
    {n : ℕ} (v : Table K A n) (ok : v.Valid C D θ inside edge) : Group (Site n) :=
  letI : Mul (Site n) := ⟨fun x y=>v.mul (x,y)⟩
  letI : One (Site n) := ⟨v.unit⟩
  letI : Inv (Site n) := ⟨v.inv⟩
  Group.ofLeftAxioms ok.1 ok.2.1 ok.2.2.1

/-- The extracted certified table carries both the marked map needed for
the next HNN extension and the colour of every vertex. -/
def tiledRetainer {A : Type} [Fintype A] (s : Growth.Table.{0})
    (inside : (s.K → A) → Prop) (edge : A → A → Prop)
    [DecidablePred inside] [DecidableRel edge] (colors : List A) (cs_all : ∀ c,c∈colors)
    (h : Nonempty (Stage.Counts s.C s.D s.theta inside edge)) :
    (p : Growth.Retainer s) × {x : p.P → A // ∀ g,
        inside (fun k=>x (g*p.base k)) ∧ edge (x g) (x (g*p.time))} :=
  let found := extract s.C s.D s.theta inside edge (FinEnum.toList s.K) FinEnum.mem_toList colors cs_all h
  let v := found.2.val
  let ok := found.2.property
  letI := tableGroup v ok
  let keep : Growth.Retainer s := {
    P := Site found.1
    base := {toFun := v.base, map_one' := ok.2.2.2.1, map_mul' := ok.2.2.2.2.1}
    time := v.time
    rel := ok.2.2.2.2.2.1 }
  ⟨keep, v.color, ok.2.2.2.2.2.2⟩

end BallierStein.Search
