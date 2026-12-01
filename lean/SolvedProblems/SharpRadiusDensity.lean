module

public import SolvedProblems.SharpIsotropicCube
public import SolvedProblems.SharpRadiusAbsolute

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Real

/-- Both quantitative bounds in the main theorem hold at the closed endpoint. -/
theorem density_theorem {n : ℕ} {f : Space (n+1)→ℝ} (hf : IsotropicDensity (n+1) f)
    (x : Space (n+1)) (hx : ‖x‖≤√3) :
    exp (-level (n+1))*f 0≤f x ∧ exp (-√6)/√(2*π*exp 1)≤(f x)^(1/((n+1:ℕ):ℝ)) :=
  ⟨relative_bound hf x hx,absolute_bound hf x hx⟩

end IsotropicRadius
