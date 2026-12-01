module

public import SolvedProblems.SpatialLossEstimates
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]

def pairBound (z : Space d × Space d) := 2*(‖z.1‖^2+‖z.2‖^2)
def variance (w : Space d) := ∫ z, transverse w (z.1-z.2) ∂P.prod P

theorem pair_integrable (moment : Integrable (fun x : Space d => ‖x‖^2) P) : Integrable pairBound (P.prod P) :=
  ((moment.comp_fst P).add (moment.comp_snd P)).const_mul 2

theorem pair_bound {w : Space d} (hw : ‖w‖≤1) (z : Space d × Space d) :
    ‖transverse w (z.1-z.2)‖≤pairBound z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (transverse_nonneg hw _)]
  unfold pairBound transverse
  have ns := norm_sub_le z.1 z.2
  nlinarith [mul_self_le_mul_self (norm_nonneg _) ns,sq_nonneg (‖z.1‖-‖z.2‖),
    sq_nonneg ⟪w,z.1-z.2⟫_ℝ]

theorem pair_cont (w : Space d) : Continuous (fun z : Space d × Space d => transverse w (z.1-z.2)) := by
  unfold transverse; fun_prop

theorem variance_positive (moment : Integrable (fun x : Space d => ‖x‖^2) P)
    (nonlin : Noncollinear P) {w : Space d} (hw : ‖w‖ ≤ 1) : 0<variance P w := by
  have hf := (pair_integrable P moment).mono' (pair_cont w).aestronglyMeasurable
    (Eventually.of_forall (pair_bound hw))
  have hn (z : Space d × Space d) := transverse_nonneg hw (z.1-z.2)
  have nonneg : 0≤variance P w := integral_nonneg hn
  apply lt_of_le_of_ne nonneg
  intro eq
  have hz := (integral_eq_zero_iff_of_nonneg (μ:=P.prod P) hn hf).mp eq.symm
  obtain ⟨a,ha⟩ := (Measure.ae_ae_of_ae_prod hz).exists
  apply nonlin a w
  filter_upwards [ha] with x hx
  have h := transverse_zero hw (z:=a-x) hx
  refine ⟨-⟪w,a-x⟫_ℝ,?_⟩
  rw [neg_smul,←h]; abel

/-- A positive constant uniform over the entire closed unit ball of directions. -/
theorem variance_floor (moment : Integrable (fun x : Space d => ‖x‖^2) P) (nonlin : Noncollinear P) :
    ∃ v : ℝ, 0<v ∧ ∀ w : Space d, ‖w‖≤1 → v≤variance P w := by
  let K := Metric.closedBall (0:Space d) 1
  have cont : ContinuousOn (variance P) K := by
    apply continuousOn_of_dominated (bound:=pairBound)
    · exact fun w _ => (pair_cont w).aestronglyMeasurable
    · intro w mem
      exact Eventually.of_forall (pair_bound (by simpa [K,Metric.mem_closedBall] using mem))
    · exact pair_integrable P moment
    · apply Eventually.of_forall
      intro z
      unfold transverse
      exact (by fun_prop : Continuous (fun w : Space d => ‖z.1-z.2‖^2 - ⟪w,z.1-z.2⟫_ℝ^2)).continuousOn
  obtain ⟨v,mem,minimal⟩ := (isCompact_closedBall (0:Space d) 1).exists_isMinOn
    (⟨0,by simp [K,Metric.mem_closedBall]⟩ : K.Nonempty) cont
  exact ⟨variance P v,variance_positive P moment nonlin (by simpa [K,Metric.mem_closedBall] using mem),
    fun w hw => minimal (by simpa [K,Metric.mem_closedBall] using hw)⟩

end SpatialPowerQuantiles
