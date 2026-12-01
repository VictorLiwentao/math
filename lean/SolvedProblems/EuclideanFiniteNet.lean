module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude.Dvoretzky
open Set Filter Metric
open scoped Topology
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finite_sphere_net (δ : ℝ) (hδ : 0<δ) :
    ∃ T : Finset V, (∀ u∈T,‖u‖=1) ∧ ∀ x : V,‖x‖=1 → ∃u∈T,‖x-u‖<δ := by
  classical
  obtain ⟨s,hs,hfin,hcover⟩ := (isCompact_sphere (0:V) 1).finite_cover_balls hδ
  refine ⟨hfin.toFinset, fun u hu => ?_,fun x hx => ?_⟩
  · have := hs (hfin.mem_toFinset.mp hu)
    simpa [Metric.mem_sphere,dist_zero_right] using this
  · have hin : x∈Metric.sphere (0:V) 1 := by simpa [Metric.mem_sphere] using hx
    obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp (hcover hin)
    exact ⟨u,hfin.mem_toFinset.mpr hu,by simpa [Metric.mem_ball,dist_eq_norm] using h⟩

theorem extend_sphere_net {δ : ℝ} (h0 : 0<δ) (hs : δ<1/4)
    (T : Finset V) (cover : ∀x : V, ‖x‖=1 → ∃u∈T, ‖x-u‖<δ)
    (B : V →L[ℝ] X) (good : ∀u∈T, |‖B u‖-1|≤δ) :
    ∃ S : V →L[ℝ] X, (∀x, ‖S x‖≤‖x‖) ∧ ∀x,(1-6*δ)*‖x‖≤‖S x‖ := by
  have unit (x : V) (hx : ‖x‖=1) : |‖B x‖ - 1| ≤ δ + ‖B‖*δ := by
    obtain ⟨u,hu,hxu⟩ := cover x hx
    have H := abs_norm_sub_norm_le (B x) (B u)
    rw [←map_sub] at H
    have L := (B.le_opNorm (x-u)).trans (mul_le_mul_of_nonneg_left hxu.le (norm_nonneg _))
    exact (abs_sub_le (‖B x‖) (‖B u‖) 1).trans (by linarith [good u hu])
  have iu : ‖B‖≤1+δ+‖B‖*δ := ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    fun x hx => by linarith [(abs_le.mp (unit x hx)).2]
  have C : ‖B‖≤2 := by
    have H := mul_le_mul_of_nonneg_left hs.le (norm_nonneg B)
    linarith
  have Cd := mul_le_mul_of_nonneg_right C h0.le
  have op : ‖B‖≤1+3*δ := by linarith
  have lo (x : V) : (1-3*δ)*‖x‖≤‖B x‖ := by
    by_cases hx : x=0
    · simp [hx]
    have nz := norm_pos_iff.mpr hx
    have hu : ‖(‖x‖⁻¹ : ℝ) • x‖=1 := by simp [norm_smul, inv_mul_cancel₀ nz.ne']
    have H := (abs_le.mp (unit _ hu)).1
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz)] at H
    have h' : 1-3*δ≤ ‖B x‖ / ‖x‖ := by rw [div_eq_inv_mul];linarith
    exact (le_div_iff₀ nz).mp h'
  let S := (1+3*δ)⁻¹ • B
  have den : 0<1+3*δ := by linarith
  have sn (x : V) : ‖S x‖ = ‖B x‖ / (1+3*δ) := by
    simp [S, norm_smul,Real.norm_eq_abs,abs_of_pos den,div_eq_inv_mul]
  refine ⟨S,fun x => ?_,fun x => ?_⟩
  · rw [sn,div_le_iff₀ den]
    exact (B.le_opNorm _).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right op (norm_nonneg x))
  · rw [sn,le_div_iff₀ den]
    apply le_trans _ (lo x)
    calc
      _ = ((1-6*δ)*(1+3*δ))*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (norm_nonneg x)

end BanachMagnitude.Dvoretzky
