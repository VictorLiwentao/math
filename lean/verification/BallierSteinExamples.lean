import SolvedProblems.BallierSteinDomino
import SolvedProblems.BallierSteinFiniteCheck
import Lean.Util.CollectAxioms

/-! Executable checks for the public decider, its stage algorithms and the axiom audit. Run with
`lake env lean verification/BallierSteinExamples.lean` in the Lean project. -/
namespace BallierStein.Examples
open Balance

/-- The two inequalities require exactly x = 1/2. -/
private def lowerHalf : Form 1 := ofCoeffs 1 (fun _ => 2) (-1)
private def upperHalf : Form 1 := ofCoeffs 1 (fun _ => -2) 1

#guard (solve [lowerHalf, upperHalf]).map (fun x => x 0) == some (1/2 : ℚ)
#guard !(solve [lowerHalf, ofCoeffs 1 (fun _ => -1) 0]).isSome

/- One block and one allowed edge give one unit of each count. -/
#guard ((solveCounts [()] ([] : List Unit) (fun _ b => b)
    (fun _ => true) (fun _ _ => true)).map fun m => (m.1 (), m.2 () ())) == some (1,1)
#guard !(solveCounts [()] ([] : List Unit) (fun _ b => b)
    (fun _ => false) (fun _ _ => true)).isSome

/- Translation swaps the two blocks, and only alternating edges are allowed.
The normalized masses are halves. Clearing denominators yields equal positive
integer masses on both blocks and the two allowed edges. -/
#guard (solveCounts [false,true] [()] (fun _ b => !b) (fun _ => true)
    (fun b c => b != c)).any fun m =>
    let k := m.1 false
    k > 0 && m.1 true == k && m.2 false true == k && m.2 true false == k &&
      m.2 true true == 0 && m.2 false false == 0

private abbrev Base := Multiplicative (Fin 1)
private abbrev EdgeGroup : Subgroup Base := ⊤
private def edgeMap : EdgeGroup ≃* EdgeGroup := MulEquiv.refl _
private def edgeTest (permitted : Bool) : Bool :=
  letI : DecidablePred (· ∈ EdgeGroup) := fun x => isTrue (Subgroup.mem_top x)
  letI : Fintype EdgeGroup := Fintype.subtype Finset.univ (fun x => ⟨fun _ => Subgroup.mem_top x, fun _ => Finset.mem_univ x⟩)
  (Search.searchAt EdgeGroup EdgeGroup edgeMap (fun _ : Base → Unit => True)
    (fun _ _ => permitted = true) [1] [()] 0).isSome

/- At order one the positive and negative tests exhaust every multiplication
and colour table, including all choices of marked generator images. -/
#guard edgeTest true
#guard !(edgeTest false)

/-- Forbid the only colour at the identity. Evaluating it at stage one
    also executes quotient selection and base growth at stage zero. -/
private def forbidOnlyColour : StageDecision.Input 1 := [[([],0)]]

#guard Domino.decideCode ⟨1,[]⟩
#guard !(Domino.decideCode ⟨0,[]⟩)
#guard !(Domino.decideCode ⟨2,[[]]⟩)
#guard !(StageDecision.bit (Domino.stage 1) forbidOnlyColour)

end BallierStein.Examples

#print axioms BallierStein.Domino.theorem_one
#print axioms BallierStein.Domino.decideCode_correct
#print axioms BallierStein.Domino.group_offsets_periodic
#print axioms BallierStein.Domino.not_virtually_free
#print axioms BallierStein.FiniteCheck.legal_coloring_counts

-- Fail the audit if any named declaration in the formalization depends on
-- a proof placeholder, an additional mathematical axiom, or a compiler axiom.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  for (name, _) in env.constants do
    if `BallierStein |>.isPrefixOf name then
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
