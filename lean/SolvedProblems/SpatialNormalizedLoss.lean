module

public import SolvedProblems.SpatialLossEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ}

def tailConstant (p : ℝ) := 2*p*(3:ℝ)^(p-1)*(2:ℝ)^(3-p)
def coefficient (p : ℝ) := 1/(2*(2:ℝ)^(p-2))
def errorBound (p R : ℝ) (z : Space d) := if ‖z‖≤R/2 then 2*‖z‖^p/R^(p-2) else tailConstant p*‖z‖^2
def localTransverse (p : ℝ) (w c z : Space d) := if ‖z‖≤‖c‖/2 then coefficient p*transverse w (z-c) else 0

theorem tailScale {p R a : ℝ} (hp : 2≤p) (hp' : p≤3) (hr : 0<R) (ha : 0≤a) (h : R≤2*a) :
    R*a^(p-1) ≤ R^(p-2)*(2:ℝ)^(3-p)*a^2 := by
  have rsum : R=R^(p-2)*R^(3-p) := by
    rw [←Real.rpow_add hr]; norm_num
  have xsum : a^2 = a^(p-1)*a^(3-p) := by
    rw [←Real.rpow_add_of_nonneg ha (by linarith) (by linarith),show p-1+(3-p)=(2:ℝ) by ring]
    norm_cast
  have hh := Real.rpow_le_rpow hr.le h (sub_nonneg.mpr hp')
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha] at hh
  calc
    _ = R^(p-2)*R^(3-p)*a^(p-1) := by nth_rw 1 [rsum]
    _ ≤ R^(p-2)*((2:ℝ)^(3-p)*a^(3-p))*a^(p-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (Real.rpow_nonneg ha _)
    _ = _ := by rw [xsum]; ring

theorem error_bounds {p R : ℝ} (hp : 2≤p) (hR : 0<R) (x : Space d) :
    0≤errorBound p R x ∧ errorBound p R x ≤ (2+tailConstant p)*‖x‖^2 := by
  have hc : 0≤tailConstant p := by unfold tailConstant; positivity
  have ax : ‖x‖^p = ‖x‖^2*‖x‖^(p-2) := by
    have H := Real.rpow_add_of_nonneg (norm_nonneg x) (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr hp)
    rw [show 2+(p-2)=p by ring,Real.rpow_two] at H
    exact H
  unfold errorBound
  split_ifs with h
  · constructor
    · positivity
    · have le := Real.rpow_le_rpow (norm_nonneg x) (by linarith : ‖x‖≤R) (sub_nonneg.mpr hp)
      rw [ax]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
      nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg ‖x‖),
        mul_nonneg (mul_nonneg hc (sq_nonneg ‖x‖)) (Real.rpow_nonneg hR.le (p-2))]
  · exact ⟨by positivity,by nlinarith [sq_nonneg ‖x‖]⟩

theorem normalized_lower {p : ℝ} (hp : 2≤p) (hp' : p≤3) {w c : Space d} (hw : ‖w‖≤1)
    (hR : 0<‖c‖) (x : Space d) :
    localTransverse p w c x-errorBound p ‖c‖ x ≤ (loss p w (x-c)-loss p w x)/‖c‖^(p-2) := by
  have rp := Real.rpow_pos_of_pos hR (p-2)
  have b := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (p-2)
  have t0 := transverse_nonneg hw (x-c)
  unfold localTransverse errorBound
  split_ifs with h
  · have nx : ‖c‖/2 ≤ ‖x-c‖ := by linarith [norm_sub_norm_le c x,norm_sub_rev c x]
    have po := Real.rpow_le_rpow (by positivity : 0≤‖c‖/2) nx (sub_nonneg.mpr hp)
    rw [Real.div_rpow (norm_nonneg c) (by norm_num : (0:ℝ)≤2)] at po
    have pox := mul_le_mul_of_nonneg_right ((div_le_iff₀ b).mp po) t0
    have hx := loss_transverse hp w (x-c)
    have hy := (loss_bounds (p:=p) (by linarith) hw x).2
    unfold coefficient
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx b.le,mul_le_mul_of_nonneg_right hy b.le]
  · simp only [zero_sub]
    apply (le_div_iff₀ rp).mpr
    have nx : ‖x-c‖≤3*‖x‖ := by linarith [norm_sub_le x c]
    have ny : ‖x‖≤3*‖x‖ := by linarith [norm_nonneg x]
    have hd := loss_difference hp hw nx ny
    rw [sub_sub_cancel_left,norm_neg,Real.mul_rpow (by norm_num : (0:ℝ)≤3) (norm_nonneg x)] at hd
    have tail := tailScale hp hp' hR (norm_nonneg x) (by linarith : ‖c‖≤2*‖x‖)
    have fac : 0≤2*p*(3:ℝ)^(p-1) := by positivity
    unfold tailConstant
    nlinarith [abs_le.mp hd,mul_le_mul_of_nonneg_left tail fac]

end SpatialPowerQuantiles
