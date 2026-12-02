module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace ReuleauxThreeCornerDeficit

/-- On the three unit-equidistant vertices, all positive distance powers have
matrix entries zero on the diagonal and one off the diagonal. -/
noncomputable def vertexEnergy (w : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else w i * w j

/-- For any normalized corner weights the energy deficit is exactly their
squared Euclidean distance to uniform weights. -/
theorem deficit (w : Fin 3 → ℝ) (mass : ∑ i, w i = 1) :
    2 / 3 - vertexEnergy w = ∑ i, (w i - 1 / 3) ^ 2 := by
  simp only [Fin.sum_univ_three] at mass
  simp only [vertexEnergy, Fin.sum_univ_three]
  norm_num
  rw [show w 2 = 1 - w 0 - w 1 by linarith]
  ring

/-- Uniform weights are the only weights of total mass one that attain
the corner energy 2/3. -/
theorem unique_uniform_weights (w : Fin 3 → ℝ) (mass : ∑ i, w i = 1) :
    vertexEnergy w ≤ 2 / 3 ∧ (vertexEnergy w = 2 / 3 ↔ ∀ i, w i = 1 / 3) := by
  have identity := deficit w mass
  have nonnegative (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :=
    sq_nonneg (w i - 1 / 3)
  refine ⟨by linarith [Finset.sum_nonneg nonnegative], ?_⟩
  constructor
  · intro optimal i
    have zero : ∑ i, (w i - 1 / 3) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg nonnegative).mp zero i (Finset.mem_univ i)))
  · intro uniform
    simp only [uniform, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at identity
    linarith

end ReuleauxThreeCornerDeficit
