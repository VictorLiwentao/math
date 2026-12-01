module
public import SolvedProblems.WetShellPolar

@[expose] public section
noncomputable section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Topology Pointwise
def half (x u : Plane) := {z | 0≤⟪u,z-x⟫_ℝ}
theorem half_meas (x u : Plane) : MeasurableSet (half x u) := measurableSet_le measurable_const (by fun_prop)
def direction (x : Plane) (ne : x≠0) : Sphere :=
  ⟨‖x‖⁻¹ • x,by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _), (norm_ne_zero_iff.mpr ne)]⟩
theorem self_direction (x : Plane) (ne : x≠0) : ‖x‖ • (direction x ne:Plane)=x := by
  simp [direction,smul_smul,norm_ne_zero_iff.mpr ne]
theorem inner_dist (v w : Sphere) : (dist v w)^2 = 2-2*⟪(v:Plane),(w:Plane)⟫_ℝ := by
  change (dist (v:Plane) (w:Plane))^2=_
  rw [dist_eq_norm,norm_sub_sq_real,unit,unit];ring
theorem cap'_le (ρ : Measure Ray) [IsProbabilityMeasure ρ] {A : Set Plane} (mA : MeasurableSet A)
    {U : Set Sphere} (mU : MeasurableSet U) (h : ∀ᵐ p ∂angular.prod ρ, rayPoint p∈A → p.1∈U) :
    (polarLaw ρ).real A≤angular.real U := by
  rw [polarLaw,map_measureReal_apply rayPoint_meas mA]
  calc
    _ ≤ (angular.prod ρ).real (Prod.fst ⁻¹' U) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
    _ = _ := by rw [←map_measureReal_apply measurable_fst mU,Measure.map_fst_prod];simp
theorem cap'_ge (ρ : Measure Ray) [IsProbabilityMeasure ρ] {A : Set Plane} (mA : MeasurableSet A)
    {U : Set Sphere} (mU : MeasurableSet U) (h : ∀ᵐ p ∂angular.prod ρ,p.1∈U → rayPoint p∈A) :
    angular.real U ≤ (polarLaw ρ).real A := by
  rw [polarLaw,map_measureReal_apply rayPoint_meas mA]
  calc
    _ = (angular.prod ρ).real (Prod.fst ⁻¹' U) := by rw [←map_measureReal_apply measurable_fst mU,Measure.map_fst_prod];simp
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem outer_halfspace {ε R : ℝ} (pos : 0<ε) (rpos : 0<R) : ∃ h>0,h≤1/10 ∧
    ∀ (ρ : Measure Ray) [IsProbabilityMeasure ρ],(∀ᵐ (r : Ray) ∂ρ,(r:ℝ)≤R+h) →
      ∀ x : Plane,R≤‖x‖ → (polarLaw ρ).real (half x x)≤ε := by
  obtain ⟨δ,dp,bd⟩ := small_balls pos
  let h := min (1/10) (R*δ^2/4)
  have hp : 0<h := lt_min (by norm_num) (by positivity)
  refine ⟨h,hp,min_le_left ..,fun ρ _ mass x hx => ?_⟩
  have nx : x≠0 := norm_pos_iff.mp (rpos.trans_le hx)
  let v := direction x nx
  have ev := (Measure.quasiMeasurePreserving_snd (μ:=angular)).ae mass
  refine (cap'_le ρ (half_meas _ _) measurableSet_ball ?_).trans (bd v).le
  filter_upwards [ev] with p hr
  intro z
  change 0≤⟪x,rayPoint p-x⟫_ℝ at z
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← self_direction x nx] at z
  change 0≤⟪‖x‖ • (v:Plane), (p.2:ℝ) • (p.1:Plane)⟫_ℝ-‖‖x‖ • (v:Plane)‖^2 at z
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),unit,mul_one] at z
  have le : ‖x‖ ≤ (p.2:ℝ)*⟪(v:Plane),(p.1:Plane)⟫_ℝ := by nlinarith [norm_pos_iff.mpr nx]
  have il := real_inner_le_norm (v:Plane) (p.1:Plane)
  rw [unit,unit,one_mul] at il
  have ip : 0<⟪(v:Plane),(p.1:Plane)⟫_ℝ := pos_of_mul_pos_right ((rpos.trans_le hx).trans_le le) p.2.2.le
  have est := le.trans (mul_le_mul_of_nonneg_right hr ip.le)
  have hsmall : h≤R*δ^2/4 := min_le_right .. 
  have geom := inner_dist v p.1
  rw [Metric.mem_ball,dist_comm]
  by_contra! bad
  have ds := mul_self_le_mul_self dp.le bad
  nlinarith [mul_nonneg (sub_nonneg.mpr il) hp.le,
    mul_nonneg (sub_nonneg.mpr (show δ^2 ≤ (dist v p.1)^2 from by nlinarith)) rpos.le,
    mul_pos rpos (sq_pos_of_pos dp)]

theorem inner_halfspace : ∃ b>0,∀ (ρ : Measure Ray) [IsProbabilityMeasure ρ] (A : ℝ),
    (∀ᵐ (r : Ray) ∂ρ,2*A≤(r:ℝ)) → ∀ x u : Plane,‖x‖≤A → b≤(polarLaw ρ).real (half x u) := by
  obtain ⟨b,bp,bd⟩ := big_balls
  refine ⟨b,bp,fun ρ _ A hm x u hx => ?_⟩
  by_cases ne : u=0
  · subst u
    have h : b≤1 := (bd (direction (EuclideanSpace.single 0 1) (by simp))).trans measureReal_le_one
    simpa [half] using h
  let v := direction u ne
  refine (bd v).trans (cap'_ge ρ (half_meas _ _) measurableSet_ball ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=angular)).ae hm] with p hr
  intro close
  have lt : dist v p.1<1 := by simpa [Metric.mem_ball,dist_comm] using close
  have dotgt : 1/2<⟪(v:Plane),(p.1:Plane)⟫_ℝ := by nlinarith [inner_dist v p.1,dist_nonneg (x:=v) (y:=p.1)]
  have test := real_inner_le_norm (v:Plane) x
  rw [unit,one_mul] at test
  change 0≤⟪u,(p.2:ℝ) • (p.1:Plane)-x⟫_ℝ
  rw [←self_direction u ne,real_inner_smul_left,inner_sub_right,real_inner_smul_right]
  exact mul_nonneg (norm_nonneg _) (by nlinarith [mul_pos (show (0:ℝ)<p.2 from p.2.2) (sub_pos.mpr dotgt)])
end WetHull.Shell
