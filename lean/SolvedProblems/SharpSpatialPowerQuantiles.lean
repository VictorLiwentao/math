module

public import SolvedProblems.SpatialCoercivity
public import SolvedProblems.SpatialHeavyEscape
public import SolvedProblems.SpatialInteriorMinimum

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Filter
open scoped Topology
/-- Every exponent below two admits a genuine probability with the natural moment for
which interior spatial quantiles exist and all of them escape every bounded set.
Here `d+2` ranges over every admissible ambient dimension. -/
theorem lower_moments_fail (d : ℕ) (p s : ℝ) (hp : 2<p) (hp' : p<3) (hs : s<2) :
    ∃ (P : Measure (Space (d+2))) (u : Space (d+2)), IsProbabilityMeasure P ∧ Noncollinear P ∧
      ‖u‖=1 ∧ Integrable (fun x => ‖x‖^(p-1)) P ∧ Integrable (fun x => ‖x‖^s) P ∧
      (∀ c w : Space (d+2), ‖w‖≤1 → Integrable (fun x => loss p w (x-c)-loss p w x) P) ∧
      (∀ α : ℝ, 0≤α → α<1 → ∃ x, ∀ y, objective P p (α • u) x ≤ objective P p (α • u) y) ∧
      (∀ A : ℝ, ∃ c, objective P p u c<A) ∧
      ∀ M : ℝ, ∀ᶠ α in 𝓝[<] (1:ℝ), ∀ x : Space (d+2),
        (∀ y, objective P p (α • u) x ≤ objective P p (α • u) y) → M<‖x‖ := by
  let β := (max s (p-1)+2)/2
  have hmax : max s (p-1)<2 := max_lt hs (by linarith)
  have hq : p-1<β := by dsimp [β]; linarith [le_max_right s (p-1)]
  have hs' : s<β := by dsimp [β]; linarith [le_max_left s (p-1)]
  have hb : 0<β := by linarith
  have hb' : β<2 := by dsimp [β]; linarith
  let P := heavyLaw d β hb
  have mq : Integrable (fun x : Space (d+2) => ‖x‖^(p-1)) P := heavy_moment d hb hq
  have m1 : Integrable (fun x : Space (d+2) => ‖x‖) P := by
    simpa using heavy_moment d hb (show (1:ℝ)<β by linarith)
  refine ⟨P,axis d,inferInstance,heavy_noncollinear d hb,axis_norm d,mq,heavy_moment d hb hs',
    fun c w hw => natural_integrable P hp.le mq hw c,?_,endpoint_unbounded hp.le hb hb' hq,
    minimizers_escape hp.le hb hb' hq⟩
  intro α ha ha'
  exact exists_minimum P hp.le m1 mq (by simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,axis_norm] using ha')

end SpatialPowerQuantiles
