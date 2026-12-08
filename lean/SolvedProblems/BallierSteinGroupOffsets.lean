module
public import SolvedProblems.BallierSteinInputs
public import SolvedProblems.BallierSteinStageDecision
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section
namespace BallierStein
open Recode

/-- Every group element has a word in the two generators and their inverses. -/
theorem signed_word_surjective {G : Type*} [Group G] (a t : G)
    (generated : Subgroup.closure ({a,t} : Set G) = ⊤) :
    Function.Surjective (evalWord (StageDecision.marks a t)) := by
  intro g
  have hg : g ∈ Subgroup.closure ({a,t} : Set G) := by rw [generated]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | ht
    · exact ⟨0 :: w, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨2 :: w, rfl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | ht
    · exact ⟨1 :: w, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨3 :: w, rfl⟩

/-- A point of the original group-offset subshift factors through a finite group quotient. -/
def GroupPeriodicWitness {G A : Type*} [Group G] (D : List (List (G × A))) : Prop :=
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (π : G →* P), Function.Surjective π ∧
    ∃ c : P → A, GroupLegal D (c ∘ π)

/-- Periodic points for word-encoded subshifts give periodic points for arbitrary
finite patterns on group elements, with the same quotient and the same coloring. -/
theorem finite_offsets_periodic {G A L : Type*} [Group G] (m : L → G)
    (surj : Function.Surjective (evalWord m))
    (periodic : ∀ W : Rules L A, (∃ x, Legal m W x) → PeriodicWitness m W)
    (D : List (List (G × A))) (tiling : ∃ x, GroupLegal D x) : GroupPeriodicWitness D := by
  obtain ⟨W, hW⟩ := represent_offsets m surj D
  obtain ⟨x, hx⟩ := tiling
  obtain ⟨P, instP, finP, π, onto, c, hc⟩ := periodic W ⟨x, (hW x).mpr hx⟩
  exact ⟨P, instP, finP, π, onto, c, (hW (c ∘ π)).mp (legal_pullback π m W c hc)⟩

end BallierStein
