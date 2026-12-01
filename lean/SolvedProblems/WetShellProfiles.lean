module
public import SolvedProblems.WetShellPolar
@[expose] public section
noncomputable section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology ContDiff
/-- Bounds for the squared radius of a compact smooth component. -/
structure Window where
  l : ℝ
  u : ℝ
  lu : l<u
  up : 0<u
namespace Window
variable (w : Window)
def mid := (w.l+w.u)/2
def bump : ContDiffBump w.mid := ⟨(w.u-w.l)/4,(w.u-w.l)/2,by linarith [w.lu],by linarith [w.lu]⟩
def f (r : ℝ) := w.bump (r^2)
@[local fun_prop] theorem meas_f : Measurable w.f := (w.bump.contDiff (n:=0)).continuous.measurable.comp (measurable_id.pow_const 2)
def F (x : Plane) := w.f ‖x‖
theorem pos_iff {r : ℝ} : 0<w.f r ↔ w.l<r^2 ∧ r^2<w.u := by
  constructor
  · intro h
    have mem : r^2∈Function.support (w.bump : ℝ→ℝ) := h.ne'
    rw [w.bump.support_eq] at mem
    change |r^2-w.mid|<(w.u-w.l)/2 at mem
    rw [abs_lt] at mem; unfold mid at *; constructor <;> linarith
  · intro ⟨lo,hi⟩
    apply w.bump.pos_of_mem_ball
    change |r^2-w.mid|<(w.u-w.l)/2
    rw [abs_lt];unfold mid;constructor <;> linarith
theorem nn (r : ℝ) : 0≤w.f r := w.bump.nonneg
theorem smooth : ContDiff ℝ ∞ w.F := w.bump.contDiff.comp (contDiff_norm_sq ℝ)
theorem plane_compact : HasCompactSupport w.F := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) (w.u+1))
  intro x hx
  have h := (w.pos_iff.mp (lt_of_le_of_ne (w.nn _) (Ne.symm hx))).2
  simp only [mem_closedBall,dist_zero_right]
  nlinarith [sq_nonneg (‖x‖-1)]
theorem plane_positive : ∃ x : Plane,0<w.F x := by
  let t := (max w.l 0+w.u)/2
  have h₁ : max w.l 0<w.u := max_lt w.lu w.up
  have hp : 0<t := by dsimp [t]; linarith [le_max_right w.l (0:ℝ),w.up]
  refine ⟨EuclideanSpace.single 0 (Real.sqrt t),w.pos_iff.mpr ?_⟩
  simp only [PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le]
  dsimp [t]; constructor <;> linarith [le_max_left w.l (0:ℝ)]
theorem plane_integral_pos : 0<∫ x,w.F x := by
  obtain ⟨x,hx⟩ := w.plane_positive
  exact integral_pos_of_integrable_nonneg_nonzero w.smooth.continuous
    (w.smooth.continuous.integrable_of_hasCompactSupport w.plane_compact) (fun y => w.nn ‖y‖) hx.ne'

def mass := ∫ x,w.F x
def dens (x : Plane) := w.F x/w.mass
theorem dens_nn (x : Plane) : 0≤w.dens x := div_nonneg (w.nn _) w.plane_integral_pos.le
theorem dens_pos {x : Plane} (h : w.l<‖x‖^2 ∧ ‖x‖^2<w.u) : 0<w.dens x := div_pos (w.pos_iff.mpr h) w.plane_integral_pos
theorem dens_smooth : ContDiff ℝ ∞ w.dens := w.smooth.div_const _
def rayMeasure := radialBase.withDensity (fun r : Ray => ENNReal.ofReal ((surface.real univ)*w.f r/w.mass))

theorem law_eq : polarLaw w.rayMeasure=volume.withDensity (fun x : Plane => ENNReal.ofReal (w.dens x)) := by
  have hm : Measurable (fun r : ℝ => surface.real univ * w.f r / w.mass) := by fun_prop
  rw [rayMeasure,polar_density hm]
  congr 1;funext x
  have h (r : ℝ) : surface.real univ*w.f r/w.mass = surface.real univ * (w.f r/w.mass) := by ring
  rw [h,ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ←mul_assoc,ENNReal.inv_mul_cancel surface_pos.ne' (measure_ne_top _ _),one_mul]
  rfl
instance : IsProbabilityMeasure (polarLaw w.rayMeasure) where
  measure_univ := by
    have hi : Integrable w.dens := (w.smooth.continuous.integrable_of_hasCompactSupport w.plane_compact).div_const w.mass
    rw [w.law_eq,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
      hi (ae_of_all _ w.dens_nn)]
    simp [dens,mass,integral_div,w.plane_integral_pos.ne']
instance : IsProbabilityMeasure w.rayMeasure where
  measure_univ := by
    have temp : SFinite w.rayMeasure := inferInstanceAs (SFinite (radialBase.withDensity _))
    have ht := measure_univ (μ:=polarLaw w.rayMeasure)
    rw [polarLaw,Measure.map_apply_of_aemeasurable rayPoint_meas.aemeasurable MeasurableSet.univ,preimage_univ,←Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul] at ht
    exact ht
theorem ray_support : ∀ᵐ (r : Ray) ∂w.rayMeasure,w.l<(r:ℝ)^2 ∧ (r:ℝ)^2<w.u := by
  have hm : Measurable (fun r : Ray => ENNReal.ofReal (surface.real univ*w.f r/w.mass)) := by fun_prop
  apply (ae_withDensity_iff hm).2
  apply ae_of_all;intro r h
  apply w.pos_iff.mp
  by_contra! no
  exact h (by simp [le_antisymm no (w.nn _)])
end Window
end WetHull.Shell
