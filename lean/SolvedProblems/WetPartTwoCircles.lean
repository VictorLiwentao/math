module
public import SolvedProblems.WetCircleThird
@[expose] public section
noncomputable section
namespace WetHull.TwoCircles
/-- The wet-part mass stays equal to the outer-circle mass on a nontrivial
interval of nonnegative depth thresholds. -/
theorem wet_plateau (p : Portion) : ∃ t₀>0,∀ t : ℝ,0≤t → t<t₀ → wetMass (law p) t=(p:ℝ) := by
  obtain ⟨b,bp,hb⟩ := inner_caps
  exact ⟨(p:ℝ)*b,mul_pos p.2.1 bp,fun _ t ht => wet_exact p hb t ht⟩
end WetHull.TwoCircles
