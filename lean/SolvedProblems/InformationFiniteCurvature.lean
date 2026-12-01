module

public import SolvedProblems.InformationAffineProfile
public import SolvedProblems.InformationLimitCurvature

@[expose] public section
noncomputable section
namespace InformationFluctuations.InformationSource
open MeasureTheory Real Set Filter
open scoped Topology

variable {n : ℕ} (s : InformationSource n)

theorem levelArg_mix (x y : ℝ) {u v : ℝ} (sum : u+v=1) :
    s.levelArg (u*x+v*y)=u*s.levelArg x+v*s.levelArg y := by
  unfold levelArg
  linear_combination -s.entropy*sum

theorem level_nonnegative (a : ℝ) : 0≤s.levelVol a := ENNReal.toReal_nonneg

theorem profile_positive (z : ℝ) :
    0<s.smoothedDensity z ↔ 0<s.levelVol (s.levelArg z) := by
  unfold smoothedDensity
  exact mul_pos_iff_of_pos_left (mul_pos (sqrt_pos.mpr (by unfold dim;positivity)) (exp_pos _))

theorem root_profile_concave : ConcaveOn ℝ {z | 0<s.smoothedDensity z}
    (fun z=>(s.levelVol (s.levelArg z))^((dim n)⁻¹)) := by
  have D : 0<dim n := by unfold dim;positivity
  have cmp {x y : ℝ} (hx : 0<s.smoothedDensity x) (hy : 0<s.smoothedDensity y)
      {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) :=
    s.levelVol_root (s.levelArg x) (s.levelArg y) ((s.profile_positive x).mp hx)
      ((s.profile_positive y).mp hy) hu hv sum
  constructor
  · intro x hx y hy u v hu hv sum
    change 0<s.smoothedDensity (u*x+v*y)
    rcases hu.eq_or_lt with e|pau
    · subst u;simp_all
    rcases hv.eq_or_lt with e|pav
    · subst v;simp_all
    apply (s.profile_positive _).mpr
    have h:=cmp hx hy pau pav sum
    rw [←s.levelArg_mix _ _ sum] at h
    by_contra! hz
    have zero:=le_antisymm hz (s.level_nonnegative _)
    rw [zero,Real.zero_rpow (inv_ne_zero D.ne')] at h
    exact (not_lt_of_ge h) (add_pos (mul_pos pau (Real.rpow_pos_of_pos ((s.profile_positive _).mp hx) _))
      (mul_pos pav (Real.rpow_pos_of_pos ((s.profile_positive _).mp hy) _)))
  · intro x hx y hy u v hu hv sum
    rcases hu.eq_or_lt with e|pau
    · subst u;simp_all
    rcases hv.eq_or_lt with e|pav
    · subst v;simp_all
    simpa only [smul_eq_mul,s.levelArg_mix x y sum] using cmp hx hy pau pav sum

theorem profile_identity (z : ℝ) (hp : 0<s.smoothedDensity z) :
    exp ((sqrt (dim n))⁻¹*z+((sqrt (dim n))⁻¹)^2*log (s.smoothedDensity z)) =
      exp ((dim n)⁻¹*(log (sqrt (dim n))-s.entropy))*(s.levelVol (s.levelArg z))^((dim n)⁻¹) := by
  let r := sqrt (dim n)
  have hd : 0<dim n := by unfold dim;positivity
  have hr : 0<r := sqrt_pos.mpr hd
  have hr2 : r^2=dim n := sq_sqrt hd.le
  have hp' := (s.profile_positive z).mp hp
  rw [Real.rpow_def_of_pos hp',←Real.exp_add]
  congr 1
  rw [smoothedDensity,Real.log_mul (mul_ne_zero hr.ne' (exp_pos _).ne') hp'.ne',
    Real.log_mul hr.ne' (exp_pos _).ne',Real.log_exp,levelArg]
  change r⁻¹*z+(r⁻¹)^2*(log r+ -(s.entropy+r*z)+log (s.levelVol (s.levelArg z)))=_
  have ids : (dim n)⁻¹=(r⁻¹)^2 := by rw [←hr2,inv_pow]
  change _=(dim n)⁻¹*(log r-s.entropy)+log (s.levelVol (s.levelArg z))*(dim n)⁻¹
  rw [ids]
  field_simp
  <;> ring

theorem exponential_profile_concave : ConcaveOn ℝ {z | 0<s.smoothedDensity z}
    (fun z=>exp ((sqrt (dim n))⁻¹*z+((sqrt (dim n))⁻¹)^2*log (s.smoothedDensity z))) := by
  let C := exp ((dim n)⁻¹*(log (sqrt (dim n))-s.entropy))
  have h:=s.root_profile_concave.smul (c:=C) (exp_pos _).le
  apply h.congr
  intro x hx
  exact (s.profile_identity x hx).symm

end InformationFluctuations.InformationSource
