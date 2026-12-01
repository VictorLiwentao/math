module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open MeasureTheory Set Filter Topology Real
variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem integrable_exp_equiv_norm (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X) :
    Integrable (fun u => exp (-‖e u‖)) := by
  let V := EuclideanSpace ℝ (Fin d)
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have eq (x : V) : x=0 := Subsingleton.elim _ _
    simpa only [eq,map_zero,norm_zero,neg_zero,exp_zero] using (integrable_const (μ:=(volume:Measure V)) (1:ℝ))
  | inr h =>
    let A := ‖e.symm.toContinuousLinearMap‖+1
    have hA : 0<A := by dsimp [A]; positivity
    have hrad : Integrable (fun u : V => exp (-A⁻¹*‖u‖)) := by
      apply (integrable_fun_norm_addHaar volume (f:=fun y => exp (-A⁻¹*y))).2
      have H := integrableOn_rpow_mul_exp_neg_mul_rpow
        (s:=((Module.finrank ℝ V-1 : ℕ):ℝ)) (p:=1) (b:=A⁻¹)
        (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) zero_lt_one (inv_pos.mpr hA)
      simpa only [rpow_natCast,rpow_one,smul_eq_mul] using H
    apply hrad.mono' (by fun_prop)
    filter_upwards with u
    simp only [Real.norm_eq_abs,abs_exp,exp_le_exp]
    have hdist := e.symm.toContinuousLinearMap.le_opNorm (e u)
    have hdist' : ‖u‖ ≤ A*‖e u‖ := by
      simpa [A,add_mul] using hdist.trans (le_add_of_nonneg_right (norm_nonneg (e u)))
    have := (div_le_iff₀ hA).mpr (hdist'.trans_eq (mul_comm _ _))
    simpa only [neg_mul,neg_le_neg_iff,div_eq_inv_mul] using this

end BanachMagnitude
