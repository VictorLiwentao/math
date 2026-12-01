module

public import SolvedProblems.BanachProjectionWeights
public import SolvedProblems.BanachLayerEnergy

@[expose] public section
noncomputable section
namespace BanachMagnitude.PowerProjections
open Finset MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ} {ν : Measure (SpectralSpace d)} {N : SpectralSpace d → ℝ} (m : PowerProjections ν N)

theorem feature_error (x : SpectralSpace d) {p η : ℝ} (p0 : 0<p) (p1 : p<1) (hη : 0≤η)
    (uniform : ∀ t∈Icc (0:ℝ) ‖x‖, |t^p-t|≤η) :
    |(∫ u, |m.coordinateFeature p x u| ∂ν) - (N x)^p| ≤ η * m.coordinateBudget := by
  let q (u : SpectralSpace d) := |inner ℝ x u|^p /m.moment p
  have qi : Integrable q ν := (m.finite x p0 p1).div_const _
  have qv : ∫ u,q u ∂ν = (N x)^p := by
    simp only [q,integral_div,m.value x p0 p1,mul_div_cancel_left₀ _ (m.pos p0 p1).ne']
  have bound (u : SpectralSpace d) :
      ‖|m.coordinateFeature p x u| - q u‖ ≤ η*m.radialWeight p u := by
    let t := |inner ℝ x (sphereDirection u)|
    have ht : t∈Icc (0:ℝ) ‖x‖ := ⟨abs_nonneg _,(abs_real_inner_le_norm x _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (direction_norm u))⟩
    have hq : q u = t^p*m.radialWeight p u := by
      unfold q radialWeight t; rw [←pow_direction x u p0]; ring
    rw [hq,coordinateFeature,abs_mul,abs_of_nonneg (m.weight_nonneg p0 p1 u)]
    change |t*m.radialWeight p u-t^p*m.radialWeight p u| ≤ _
    rw [←sub_mul,abs_mul,abs_of_nonneg (m.weight_nonneg p0 p1 u),abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (uniform _ ht) (m.weight_nonneg p0 p1 u)
  have h := norm_integral_le_of_norm_le ((m.weight_integrable p0 p1).const_mul η)
    (ae_of_all _ bound)
  rw [integral_sub (m.feature_integrable p0 p1 x).abs qi,qv,Real.norm_eq_abs,integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (m.weight_budget p0 p1) hη)

theorem feature_convergence (x : SpectralSpace d) :
    Tendsto (fun n => ∫ u, |m.coordinateFeature (exponent n) x u| ∂ν) atTop (𝓝 (N x)) := by
  have ep (n) : 0<exponent n := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (exponent_mem n).1
  have approx : Tendsto (fun n => (∫ u, |m.coordinateFeature (exponent n) x u| ∂ν) - (N x)^(exponent n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(m.coordinateBudget+1)
    have hη : 0<η := div_pos hε (by linarith [m.budget_nonneg])
    obtain ⟨δ,hδ,H⟩ := powers_uniform ‖x‖ hη
    filter_upwards [Metric.tendsto_nhds.mp exponent_tendsto δ hδ] with n hn
    rw [Real.dist_eq,sub_zero]
    have hb := m.feature_error x (ep n) (exponent_mem n).2 hη.le (fun t ht =>
      (H t ht (exponent n) ⟨(exponent_mem n).1,(exponent_mem n).2.le⟩ hn).le)
    apply hb.trans_lt
    have : η*(m.coordinateBudget+1)=ε := div_mul_cancel₀ _ (by linarith [m.budget_nonneg])
    linarith
  have hh := (tendsto_const_nhds (x:=N x)).rpow exponent_tendsto (Or.inr zero_lt_one)
  simpa only [sub_add_cancel,zero_add,Real.rpow_one] using approx.add hh

theorem bounded_signed_energy {n : ℕ} (R : ℝ) (hR : 0≤R) (x : Fin n → SpectralSpace d)
    (hx : ∀ i, ‖x i‖ ≤ R) (a : Fin n → ℝ) :
    exp (-(2*R*m.coordinateBudget))*(∑ i,a i)^2 ≤ ∑ i,∑ j,a i*a j*exp (-(N (x i-x j))) := by
  have one (k) :
      exp (-(2*R*m.coordinateBudget))*(∑ i,a i)^2 ≤
        ∑ i,∑ j,a i*a j*exp (-(∫ u, |m.coordinateFeature (exponent k) (x i-x j) u| ∂ν)) := by
    let p := exponent k
    have hp : 0<p := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (exponent_mem k).1
    have hp' : p<1 := (exponent_mem k).2
    have H := layer_energy_bound ν (fun i => m.coordinateFeature p (x i)) (fun u => R*m.radialWeight p u)
      (fun i => m.feature_measurable p _) (fun i => m.feature_integrable hp hp' _)
      (measurable_const.mul (m.weight_measurable p)) ((m.weight_integrable hp hp').const_mul R)
      (fun u => mul_nonneg hR (m.weight_nonneg hp hp' u))
      (fun i u => (m.feature_bound hp hp' _ _).trans (mul_le_mul_of_nonneg_right (hx i) (m.weight_nonneg hp hp' u))) a
    simp only [integral_const_mul] at H
    have hleft := mul_le_mul_of_nonneg_left (m.weight_budget hp hp') (mul_nonneg (by norm_num : (0:ℝ)≤2) hR)
    apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hleft)) (sq_nonneg _)).trans
    simpa only [p,coordinateFeature,inner_sub_left,sub_mul,mul_assoc] using H
  refine le_of_tendsto_of_tendsto' (b:=atTop (α:=ℕ)) tendsto_const_nhds ?_ one
  apply tendsto_finsetSum; intro i _
  apply tendsto_finsetSum; intro j _
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (m.feature_convergence (x i-x j)).neg)

end BanachMagnitude.PowerProjections
