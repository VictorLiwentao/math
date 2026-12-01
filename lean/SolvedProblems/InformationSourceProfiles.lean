module

public import SolvedProblems.InformationExponentialSmoothing
public import SolvedProblems.InformationLevelBrunn

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Real Set Filter
open scoped ENNReal Pointwise Topology
variable {n : ℕ} (s : InformationSource n)

theorem mem_level {p : Space n→ℝ} {t : ℝ} {x : Space n} :
    x∈levelAbove p t ↔ 0<p x ∧ information p x<t := by
  change exp (-t)<p x ↔ _
  constructor
  · intro h
    have hp:0<p x := (exp_pos _).trans h
    exact ⟨hp,by unfold information; linarith [((lt_log_iff_exp_lt hp).mpr h)]⟩
  · rintro ⟨hp,h⟩
    apply (lt_log_iff_exp_lt hp).mp
    unfold information at h;linarith

namespace InformationSource

theorem levels_combine (a b : ℝ) {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (sum : u+v=1) :
    RadiusSections.Combine u v (levelAbove s.density a) (levelAbove s.density b) (levelAbove s.density (u*a+v*b)) := by
  intro x hx y hy
  obtain ⟨px,ix⟩:=mem_level.mp hx
  obtain ⟨py,iy⟩:=mem_level.mp hy
  refine mem_level.mpr ⟨s.logConcave.1 px py hu hv sum,?_⟩
  have le:=s.logConcave.2 px py hu hv sum
  simp only [smul_eq_mul] at le
  rcases hu.eq_or_lt with h|h
  · subst u;simp_all
  · exact le.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ix h) (mul_le_mul_of_nonneg_left iy.le hv))

theorem level_convex (a : ℝ) : Convex ℝ (levelAbove s.density a) := by
  intro x hx y hy u v hu hv sum
  have h:=s.levels_combine a a hu hv sum x hx y hy
  rwa [←add_mul,sum,one_mul] at h

theorem level_finite (a : ℝ) : volume (levelAbove s.density a) ≠ ∞ := by
  let f (x : Space n) := ENNReal.ofReal (s.density x)
  let c := ENNReal.ofReal (exp (-a))
  have mc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have m := mul_meas_ge_le_lintegral (μ:=volume) (f:=f) s.measurable.ennreal_ofReal c
  have mass : (∫⁻ x,f x)=1 := by
    have h:=isProbabilityMeasure_iff.mp s.probability
    rwa [densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have sub : levelAbove s.density a ⊆ {x|c≤f x} := fun x h=> ENNReal.ofReal_le_ofReal (le_of_lt h)
  have bound : c*volume (levelAbove s.density a)≤1 := by
    calc c*volume (levelAbove s.density a) ≤ c*volume {x|c≤f x} := by gcongr
         _ ≤ 1 := m.trans_eq mass
  intro inf
  simp [inf,mc] at bound

def levelVol (a : ℝ) := volume.real (levelAbove s.density a)

theorem levelVol_root (a b : ℝ) (pa : 0<s.levelVol a) (pb : 0<s.levelVol b)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) :
    u*(s.levelVol a)^((dim n)⁻¹)+v*(s.levelVol b)^((dim n)⁻¹) ≤ (s.levelVol (u*a+v*b))^((dim n)⁻¹) := by
  simpa [dim,levelVol] using InformationLevels.volume_root_bm (Nat.succ_ne_zero n)
    (s.level_convex a) (s.level_convex b) (s.level_convex (u*a+v*b))
    (s.level_finite a) (s.level_finite b) (s.level_finite (u*a+v*b)) pa pb hu hv sum (s.levels_combine a b hu.le hv.le sum)

end InformationSource
end InformationFluctuations
