module
public import SolvedProblems.BallierSteinStageDecision
public import SolvedProblems.BallierSteinRetainer

@[expose] public section
namespace BallierStein.StageDecision
open Recode Growth

/-- The answer calculated at an individual finite-base stage for its scheduled input. -/
def bit (s : Table.{0}) (D : Input n) : Bool :=
  decision (FinEnum.toList s.K) s.theta s.a D

/-- On the positive branch return both the finite marked group and its legal
colouring. The search for finite tables is total by the integral certificate. -/
def positive (s : Table.{0}) : {n : ℕ} → (D : Input n) → bit s D=true →
    (p : Retainer s) × {x : p.P → Fin n // Legal (marks (p.base s.a) p.time) D x}
  | 0, _, yes => by contradiction
  | n+1, D, yes =>
    let cert := successful_counts _ FinEnum.mem_toList s.theta s.a D yes
    let pair := Search.tiledRetainer s (inside D s.a) (alongT D) (allBlocks D) (allBlocks_complete D) cert
    ⟨pair.1,decode D pair.2.val,decoded_on_quotient pair.1.base s.a _ D _ pair.2.property⟩

/-- Negative decisions retain the trivial map. Positive decisions retain the
particular finite marked map exhibited by the stage algorithm. -/
def select (s : Table.{0}) (D : Input n) : Retainer s :=
  if h : bit s D=true then (positive s D h).1 else .trivial s

theorem selected_coloring (s : Table.{0}) (D : Input n) (yes : bit s D=true) :
    ∃ x, Legal (marks ((select s D).base s.a) (select s D).time) D x := by
  let legal (p : Retainer s) := ∃ x, Legal (marks (p.base s.a) p.time) D x
  change legal (select s D)
  have eq : select s D = (positive s D yes).1 := dite_eq_left yes
  rw [eq]
  exact ⟨_,(positive s D yes).2.property⟩

end BallierStein.StageDecision
