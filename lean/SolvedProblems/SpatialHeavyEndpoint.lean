module

public import SolvedProblems.SpatialGeometricLaw
public import SolvedProblems.SpatialNaturalMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
variable {d : ℕ}
theorem axial_loss {p : ℝ} (hp : 1≤p) (t : ℝ) :
    loss p (axis d) (t • axis d) = if 0≤t then 2*t^p else 0 := by
  rw [loss_factor hp,norm_smul,Real.norm_eq_abs,axis_norm,mul_one,real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm]
  by_cases h : 0≤t
  · rw [if_pos h,abs_of_nonneg h]
    have pw := rpow_step h (sub_nonneg.mpr hp)
    rw [sub_add_cancel] at pw
    rw [pw]; ring
  · simp [h,abs_of_neg (lt_of_not_ge h)]
theorem axial_increment {p a R : ℝ} (hp : 1≤p) (ha : 0≤a) (hr : 0≤R) :
    loss p (axis d) (a • axis d-R • axis d)-loss p (axis d) (a • axis d) ≤ 0 := by
  rw [←sub_smul,axial_loss hp,axial_loss hp,if_pos ha]
  split_ifs with h
  · linarith [Real.rpow_le_rpow h (by linarith : a-R≤a) (by linarith : 0≤p)]
  · linarith [Real.rpow_nonneg ha p]

theorem orthogonal_increment {p R : ℝ} (hp : 2≤p) (hr : 1≤R) (v : Space (d+2))
    (hv : ‖v‖=1) (orth : ⟪axis d,v⟫_ℝ=0) :
    loss p (axis d) (v-R • axis d)-loss p (axis d) v ≤ (2:ℝ)^(p-1)*R^(p-2) := by
  have hr' : 0<R := by linarith
  let N := ‖v-R • axis d‖
  have nsq : N^2=1+R^2 := by
    dsimp [N]
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (axis d) v,orth,norm_smul,
      axis_norm,hv,Real.norm_eq_abs,abs_of_pos hr']; ring
  have n0 : 0≤N := norm_nonneg _
  have nr : R≤N := by nlinarith
  have n2 : N≤2*R := by nlinarith [sq_nonneg (R-1)]
  have gap : R*(N-R)≤1 := by nlinarith [mul_nonneg n0 (sub_nonneg.mpr nr)]
  have cost : loss p (axis d) (v-R • axis d) = N^(p-1)*(N-R) := by
    rw [loss_factor (by linarith : 1≤p),inner_sub_right,orth,real_inner_smul_right,
      real_inner_self_eq_norm_sq,axis_norm]; dsimp [N]; ring
  have pos0 := (loss_bounds (by linarith : 1≤p) (axis_norm d).le v).1
  rw [cost]
  have nh := Real.rpow_le_rpow n0 n2 (by linarith : 0≤p-1)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr'.le] at nh
  have id := rpow_step hr'.le (sub_nonneg.mpr hp)
  rw [show p-2+1=p-1 by ring] at id
  rw [id] at nh
  have A := mul_le_mul_of_nonneg_right nh (sub_nonneg.mpr nr)
  have B := mul_le_mul_of_nonneg_left gap (show 0≤(2:ℝ)^(p-1)*R^(p-2) by positivity)
  nlinarith only [A,B,pos0]

theorem ray_integral_bound {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hq : p-1<β) (m : ℕ) :
    objective (rayLaw d β hb) p (axis d) (ray d m) ≤
      -2*(1-ratio β)*((2:ℝ)^(p-β))^m := by
  let G := geometricMeasure (success β hb)
  let F (x : Space (d+2)) := loss p (axis d) (x-ray d m)-loss p (axis d) x
  have hi : Integrable F (rayLaw d β hb) := natural_integrable _ hp (ray_moment _ hb hq) (axis_norm d).le _
  have hm : Measurable F := (((loss_continuous hp _).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp _)).measurable
  have hi' : Integrable (fun n => F (ray d n)) G := hi.comp_aemeasurable (ray_meas d).aemeasurable
  have fm : F (ray d m) = -2*((2:ℝ)^m)^p := by
    simp only [F,sub_self,ray,axial_loss (by linarith : 1≤p),if_pos (by positivity : (0:ℝ)≤2^m)]
    have hzero : loss p (axis d) 0=0 := by simp [loss,Real.zero_rpow (by linarith : p≠0)]
    rw [hzero]; ring
  let T := ({m} : Set ℕ).indicator (fun _ => -2*((2:ℝ)^m)^p)
  have ht : Integrable T G := (integrable_const _).indicator (measurableSet_singleton _)
  have ub : ∀ n, F (ray d n)≤T n := by
    intro n; by_cases e : n=m
    · subst n; simp [T,fm]
    · simp only [T,indicator_of_notMem (show n∉({m}:Set ℕ) from e)]
      exact axial_increment (by linarith) (by positivity) (by positivity)
  have h := integral_mono hi' ht ub
  have I : objective (rayLaw d β hb) p (axis d) (ray d m) = ∫ n, F (ray d n) ∂G :=
    integral_map (ray_meas d).aemeasurable hm.aestronglyMeasurable
  rw [I]
  apply h.trans_eq
  rw [show (∫ n,T n ∂G)=G.real {m} * (-2*((2:ℝ)^m)^p) by
    simpa [T,smul_eq_mul] using integral_indicator_const (-2*((2:ℝ)^m)^p) (measurableSet_singleton m)]
  have mass : G.real {m}=ratio β^m*(1-ratio β) := by
    dsimp only [G]; rw [geometricMeasure_real_singleton (success_ne hb)]; simp [success]
  rw [mass,dyadic_power]
  have id : (2:ℝ)^(p-β)=ratio β*(2:ℝ)^p := by unfold ratio; rw [←Real.rpow_add (by norm_num)]; congr 1; ring
  rw [id,mul_pow]; ring

end SpatialPowerQuantiles
