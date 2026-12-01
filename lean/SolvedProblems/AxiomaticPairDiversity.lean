module

public import SolvedProblems.DiversityApproximation
public import SolvedProblems.DiversityThetaMaximum

@[expose] public section
noncomputable section
namespace PairConflictDiversity.Dissimilarity
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On the actual unordered off-diagonal pairs each threshold program attains its value. -/
theorem exists_optimum (D : Dissimilarity I) {t : ℝ} (ht : 0<t) :
    ∃ M,SDP (D.ug t) M ∧ matrixObjective D.uw M=D.integrand t := by
  rw [D.unordered_theta ht]
  exact theta_attained .. 

end PairConflictDiversity.Dissimilarity
