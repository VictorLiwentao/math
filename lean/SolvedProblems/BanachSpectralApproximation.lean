module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open Finset MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}
abbrev SpectralSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def sphereDirection (u : SpectralSpace d) := ‖u‖⁻¹ • u
theorem direction_norm (u : SpectralSpace d) : ‖sphereDirection u‖ ≤ 1 := by
  by_cases h : u=0
  · simp [h,sphereDirection]
  · simp [sphereDirection,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,h]
theorem measurable_direction : Measurable (sphereDirection : SpectralSpace d → SpectralSpace d) := by
  unfold sphereDirection; fun_prop
theorem reconstruct_direction (u : SpectralSpace d) : ‖u‖ • sphereDirection u = u := by
  by_cases h : u=0
  · simp [h,sphereDirection]
  · simp [sphereDirection,smul_smul,h]
theorem pow_direction (x u : SpectralSpace d) {p : ℝ} (hp : 0<p) :
    |inner ℝ x (sphereDirection u)|^p * ‖u‖^p = |inner ℝ x u|^p := by
  have h := congrArg (fun v => |inner ℝ x v|^p) (reconstruct_direction u)
  rw [←Real.mul_rpow (abs_nonneg _) (norm_nonneg u)]
  simpa only [real_inner_smul_right,abs_mul,abs_norm,mul_comm] using h

theorem norm_rpow_coordinate_bound (u : SpectralSpace d) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    ‖u‖^p ≤ ∑ i, |u i|^p := by
  have iden : u = ∑ i, EuclideanSpace.single i (u i) := by
    ext j; simp [EuclideanSpace.single,PiLp.single_apply,PiLp.proj_apply,←map_sum]
  have first : ‖u‖ ≤ ∑ i, |u i| := by
    calc ‖u‖ = ‖∑ i,EuclideanSpace.single i (u i)‖ := congrArg norm iden
         _ ≤ ∑ i, ‖EuclideanSpace.single i (u i)‖ := norm_sum_le _ _
         _ = _ := by simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs]
  apply (Real.rpow_le_rpow (norm_nonneg _) first hp.le).trans
  generalize (univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _) hp.le h1).trans
      (add_le_add_right ih _)

theorem powers_uniform (M : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ t∈Icc (0:ℝ) M, ∀ p∈Icc (1/2:ℝ) 1, |p-1|<δ → |t^p-t|<ε := by
  let K := Icc (0:ℝ) M ×ˢ Icc (1/2:ℝ) 1
  have hc : ContinuousOn (fun z : ℝ×ℝ => z.1^z.2) K := fun z hz =>
    (Real.continuousAt_rpow_of_pos z (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hz.2.1)).continuousWithinAt
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ,fun t ht p hp h => ?_⟩
  simpa only [Real.rpow_one,Real.dist_eq] using H (x:=(t,p)) ⟨ht,hp⟩
    (y:=(t,(1:ℝ))) ⟨ht,by norm_num⟩ (by simpa only [dist_prod_same_left,Real.dist_eq] using h)

end BanachMagnitude
