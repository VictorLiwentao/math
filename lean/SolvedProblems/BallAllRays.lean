module

public import SolvedProblems.BallBoxDensity

@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
open scoped Topology
theorem ray_radius {k : ℕ} {L : ℝ} (h : 0<L) (v : Coordinates k) (hv : v≠0) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0<r → (r • v∈box k L ↔ r≤R) := by
  let a := |v.1|/L
  let b := ‖v.2‖
  have an : 0≤a := div_nonneg (abs_nonneg _) h.le
  have bn : 0≤b := norm_nonneg _
  have mp : 0<max a b := by
    by_contra! zero
    have za : a=0 := le_antisymm ((le_max_left ..).trans zero) an
    have zb : b=0 := le_antisymm ((le_max_right ..).trans zero) bn
    apply hv
    apply Prod.ext
    · have x : |v.1|=0 := (div_eq_zero_iff.mp za).resolve_right h.ne'
      exact abs_eq_zero.mp x
    · exact norm_eq_zero.mp zb
  refine ⟨1/max a b,one_div_pos.mpr mp,?_⟩
  intro r hr
  change |r*v.1|≤L ∧ ‖r • v.2‖≤1 ↔ _
  rw [abs_mul,abs_of_pos hr,norm_smul,Real.norm_eq_abs,abs_of_pos hr,le_div_iff₀ mp,mul_max_of_nonneg _ _ hr.le, max_le_iff]
  have aa : r*a≤1 ↔ r*|v.1|≤L := by
    dsimp [a];rw [←mul_div_assoc,div_le_one h]
  exact and_congr_left fun _ => aa.symm

def finitePositiveRays {k : ℕ} (f : Coordinates k→ℝ) : Prop :=
  ∀ q>0,∀ v≠0,IntegrableOn (rayIntegrand q f v) (Ioi 0) ∧ 0<∫ r in Ioi 0,rayIntegrand q f v r

theorem box_all_rays (k : ℕ) (β : ℝ) {L : ℝ} (h : 0<L) : finitePositiveRays (@boxDensity k β L) := by
  intro q qp v hv
  obtain ⟨R,rp,cut⟩ := ray_radius h v hv
  let g (r : ℝ) := r^(q-1)*(1+|r*v.1|)^(-β)
  have cont : Continuous (fun r : ℝ => (1+|r*v.1|)^(-β)) :=
    (continuous_const.add (continuous_id.mul_const _).abs).rpow_const fun r => Or.inl (by dsimp;positivity)
  have ig : IntervalIntegrable g volume 0 R := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<q-1)).mul_continuousOn cont.continuousOn
  have indicator : Integrable ((Ioc 0 R).indicator g) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le).mp ig).integrable_indicator measurableSet_Ioc
  have eq (r : ℝ) (hr : 0<r) : rayIntegrand q (boxDensity β L) v r=(Ioc 0 R).indicator g r := by
    by_cases rb : r≤R
    · rw [Set.indicator_of_mem (show r∈Ioc 0 R from ⟨hr,rb⟩)]
      simp only [rayIntegrand,boxDensity,Set.indicator_of_mem ((cut r hr).mpr rb)]
      rfl
    · rw [Set.indicator_of_notMem (fun h : r∈Ioc 0 R => rb h.2)]
      simp [rayIntegrand,boxDensity,Set.indicator_of_notMem (fun h => rb ((cut r hr).mp h))]
  have int : IntegrableOn (rayIntegrand q (boxDensity β L) v) (Ioi 0) :=
    indicator.integrableOn.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr;exact (eq r hr).symm)
  refine ⟨int,(setIntegral_pos_iff_support_of_nonneg_ae ?_ int).mpr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (box_nonnegative ..)
  · apply (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr rp)).trans_le
    apply measure_mono
    exact fun r hr => ⟨(mul_pos (Real.rpow_pos_of_pos hr.1 _) (box_positive ((cut r hr.1).mpr hr.2.le))).ne',hr.1⟩
end SharpBallBody
