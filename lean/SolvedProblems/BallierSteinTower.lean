module

public import SolvedProblems.BallierSteinGrowth
public import SolvedProblems.BallierSteinLimit
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
namespace BallierStein.Tower
open Growth Function

attribute [instance] Extension.groupQ Extension.finiteQ

/-- The initial finite base is cyclic of order two and the edge subgroup is trivial. -/
def first : Stage where
  K := Multiplicative (Fin 2)
  finiteK := (inferInstance : Finite (Fin 2))
  C := ⊥
  D := ⊥
  theta := MulEquiv.refl _
  proper := by
    intro eq
    have h : Multiplicative.ofAdd (1 : Fin 2) ∈ (⊥ : Subgroup (Multiplicative (Fin 2))) := eq ▸ Subgroup.mem_top _
    exact (by decide : Multiplicative.ofAdd (1 : Fin 2) ≠ 1) h

def marks (s : Stage) (a : s.K) : MarkedWords →* s.H :=
  FreeGroup.lift fun b => if b then s.t else s.base a

def firstA : first.K := Multiplicative.ofAdd (1 : Fin 2)

theorem first_onto : Surjective (marks first firstA) := by
  let f := marks first firstA
  have a : first.base firstA ∈ f.range := ⟨FreeGroup.of false,by simp [f,marks]⟩
  have t : first.t ∈ f.range := ⟨FreeGroup.of true,by simp [f,marks]⟩
  intro g
  change g∈f.range
  induction g using HNNExtension.induction_on with
  | of x =>
    have disj : x=1 ∨ x=firstA := by
      have hz : ∀ z : Fin 2, z=0 ∨ z=1 := by decide
      exact hz (Multiplicative.toAdd x)
    rcases disj with rfl|rfl
    · exact first.base.map_one ▸ f.range.one_mem
    · exact a
  | t => exact t
  | mul _ _ h k => exact f.range.mul_mem h k
  | inv _ h => exact f.range.inv_mem h

end BallierStein.Tower
