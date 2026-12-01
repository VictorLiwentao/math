module

public import SolvedProblems.BanachSpectralApproximation
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section
noncomputable section
namespace BanachMagnitude
open Finset MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}

structure PowerProjections (ν : Measure (SpectralSpace d)) (N : SpectralSpace d → ℝ) where
  nonneg (x) : 0≤N x
  moment : ℝ → ℝ
  pos {p : ℝ} (p0 : 0<p) (p1 : p<1) : 0<moment p
  finite (x) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    Integrable (fun u => |inner ℝ x u|^p) ν
  value (x) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    ∫ u, |inner ℝ x u|^p ∂ν = moment p*(N x)^p

namespace PowerProjections
variable {ν : Measure (SpectralSpace d)} {N : SpectralSpace d → ℝ} (m : PowerProjections ν N)
def radialWeight (p : ℝ) (u : SpectralSpace d) := ‖u‖^p / m.moment p
def coordinateBudget (_m : PowerProjections ν N) := ∑ i : Fin d, (1 + N (EuclideanSpace.single i 1))
theorem budget_nonneg : 0≤m.coordinateBudget := sum_nonneg fun _ _ => add_nonneg zero_le_one (m.nonneg _)
theorem weight_nonneg {p : ℝ} (p0 : 0<p) (p1 : p<1) (u) : 0≤m.radialWeight p u :=
  div_nonneg (rpow_nonneg (norm_nonneg _) _) (m.pos p0 p1).le
theorem weight_measurable (p : ℝ) : Measurable (m.radialWeight p) := by unfold radialWeight; fun_prop
include m in
theorem coordinate_integrable (i : Fin d) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    Integrable (fun u : SpectralSpace d => |u i|^p) ν := by
  simpa only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul] using
    m.finite (EuclideanSpace.single i 1) p0 p1
theorem weight_integrable {p : ℝ} (p0 : 0<p) (p1 : p<1) : Integrable (m.radialWeight p) ν := by
  have H : Integrable (fun u : SpectralSpace d => ‖u‖^p) ν := by
    apply (integrable_finsetSum univ (fun i _ => m.coordinate_integrable i p0 p1)).mono'
      (by fun_prop)
    exact ae_of_all _ fun u => by simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)] using norm_rpow_coordinate_bound u p0 p1.le
  exact H.div_const _
theorem weight_budget {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    ∫ u,m.radialWeight p u ∂ν ≤ m.coordinateBudget := by
  have ci i := m.coordinate_integrable i p0 p1
  have hp i : ∫ u : SpectralSpace d, |u i|^p ∂ν = m.moment p * (N (EuclideanSpace.single i 1))^p := by
    simpa only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul] using
      m.value (EuclideanSpace.single i 1) p0 p1
  calc
    _ ≤ ∫ u : SpectralSpace d, (∑ i, |u i|^p) / m.moment p ∂ν :=
      integral_mono (m.weight_integrable p0 p1) ((integrable_finsetSum _ (fun i _ => ci i)).div_const _)
        (fun u => div_le_div_of_nonneg_right (norm_rpow_coordinate_bound u p0 p1.le) (m.pos p0 p1).le)
    _ = ∑ i, (N (EuclideanSpace.single i 1))^p := by
      rw [integral_div,integral_finsetSum _ (fun i _ => ci i)]
      simp_rw [hp]; rw [←mul_sum,mul_div_cancel_left₀ _ (m.pos p0 p1).ne']
    _ ≤ _ := by
      apply sum_le_sum; intro i _
      let b := N (EuclideanSpace.single i 1)
      change b^p ≤ 1+b
      rcases le_total b 1 with h|h
      · have := rpow_le_one (m.nonneg _) h p0.le; linarith [m.nonneg (EuclideanSpace.single i 1)]
      · linarith [rpow_le_self_of_one_le h p1.le]

def coordinateFeature (p : ℝ) (x u : SpectralSpace d) := inner ℝ x (sphereDirection u) * m.radialWeight p u
theorem feature_measurable (p : ℝ) (x : SpectralSpace d) : Measurable (m.coordinateFeature p x) := by
  unfold coordinateFeature; exact (measurable_const.inner measurable_direction).mul (m.weight_measurable _)
theorem feature_bound {p : ℝ} (p0 : 0<p) (p1 : p<1) (x u : SpectralSpace d) :
    |m.coordinateFeature p x u| ≤ ‖x‖ * m.radialWeight p u := by
  have nn := m.weight_nonneg p0 p1 u
  rw [coordinateFeature,abs_mul,abs_of_nonneg nn]
  apply mul_le_mul_of_nonneg_right _ nn
  exact (abs_real_inner_le_norm x _).trans (mul_le_of_le_one_right (norm_nonneg _) (direction_norm u))
theorem feature_integrable {p : ℝ} (p0 : 0<p) (p1 : p<1) (x : SpectralSpace d) :
    Integrable (m.coordinateFeature p x) ν :=
  ((m.weight_integrable p0 p1).const_mul ‖x‖).mono' (m.feature_measurable _ _).aestronglyMeasurable
    (ae_of_all _ fun u => m.feature_bound p0 p1 x u)

def exponent (n : ℕ) := 1 - 1/((n:ℝ)+2)
theorem exponent_mem (n : ℕ) : 1/2 ≤ exponent n ∧ exponent n < 1 := by
  unfold exponent; constructor
  · have h : 1 / ((n:ℝ)+2) ≤ 1/2 := by gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith
  · have h : 0 < 1 / ((n:ℝ)+2) := by positivity
    linarith
theorem exponent_tendsto : Tendsto exponent atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => 1-1/((n:ℝ)+2)) atTop (𝓝 1)
  simpa only [one_div,sub_zero,Function.comp_apply] using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp h)

end PowerProjections
end BanachMagnitude
