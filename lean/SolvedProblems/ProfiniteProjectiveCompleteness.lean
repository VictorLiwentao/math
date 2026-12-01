module

public import SolvedProblems.ProfiniteBoundedMetabelian
public import SolvedProblems.ProfiniteGameTerminal

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set

/-- Continuous reductions from every predicate at the given level in Cantor space.
All groups in the range are metabelian of exponent dividing 30. -/
def CompleteOnTowers (level : ∀{X : Type},[TopologicalSpace X]→(X→Prop)→Prop) (φ : GFormula 0) :=
  level (fun T : Tower=>T.satisfies φ) ∧
    ∀A : Cantor→Prop,level A→∃f : Cantor→Tower,Continuous f ∧
      (∀x,BoundedMetabelian (f x)) ∧ ∀x,A x↔(f x).satisfies φ

/-- At each positive boldface projective level, a single parameter-free
first-order sentence of groups has complete satisfaction set on the full
space of surjective towers of finite groups. -/
theorem projective_complete_sigma (k : ℕ) :
    ∃φ : GFormula 0,CompleteOnTowers (fun {_} [_]=>SigmaLevel (k+1)) φ := by
  refine ⟨(Arena.sentence (k+1)).sentence,(Arena.terminal_prefix _).satisfaction,?_⟩
  intro A h
  letI : TopologicalSpace.IsCompletelyMetrizableSpace Cantor :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable (X:=fun _ : ℕ=>Bool)
  obtain ⟨C,closed,mat⟩:=closed_normal_form h
  refine ⟨fun x=>Tower.graph (Arena.graph C x),Arena.continuous_tower C,fun x=>⟨Tower.graph_exponent _,Tower.graph_metabelian _⟩,?_⟩
  intro x;exact (mat x).trans (Arena.tower_truth C x closed).symm

/-- Negating the same sentence gives completeness for the dual level, on
exactly the same hard family of inverse limits. -/
theorem projective_complete_pi (k : ℕ) :
    ∃φ : GFormula 0,CompleteOnTowers (fun {_} [_]=>PiLevel (k+1)) φ := by
  obtain ⟨φ,inLevel,hard⟩:=projective_complete_sigma k
  refine ⟨φ.neg,?_,?_⟩
  · change SigmaLevel (k+1) (fun T : Tower=>¬¬T.satisfies φ)
    simpa only [not_not] using inLevel
  · intro A h
    obtain ⟨f,cf,group,red⟩:=hard (fun x=>¬A x) h
    refine ⟨f,cf,group,fun x=>?_⟩
    change A x↔¬(f x).satisfies φ
    simpa only [not_not] using not_congr (red x)

end ProfiniteGraph
