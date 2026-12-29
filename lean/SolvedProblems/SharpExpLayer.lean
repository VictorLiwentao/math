module

public import SolvedProblems.SharpIsotropicCube
public import SolvedProblems.SharpRadiusLayercake

/-! Homogeneous moments of a density with concentric cubical level sets. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Cubical
open MeasureTheory Real Set
open scoped Pointwise RealInnerProductSpace

variable {d : ℕ}

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem mem_cube (x : Fin d → ℝ) : x ∈ cube d ↔ ‖x‖ ≤ radius := by
  rw [pi_norm_le_iff_of_nonneg radius_pos.le]
  simp [cube,Real.norm_eq_abs,abs_le]

theorem compact_cube (d : ℕ) : IsCompact (cube d) := by
  rw [show cube d = Metric.closedBall (0 : Fin d → ℝ) radius by ext; simp [mem_cube]]
  exact isCompact_closedBall _ _

def weight (x : Fin d → ℝ) := exp (-(level d * ‖x‖ / radius))

theorem weight_le (x : Fin d → ℝ) : weight x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (gamma_level d).1.le (norm_nonneg x)) radius_pos.le)

theorem cutoff {s : ℝ} (hs : 0<s) (x : Fin d → ℝ) :
    exp (-s) ≤ weight x ↔ x ∈ (s / level d) • cube d := by
  have L := (gamma_level d).1
  have R := radius_pos
  have A : 0<s/level d := div_pos hs L
  rw [weight,Real.exp_le_exp,neg_le_neg_iff,div_le_iff₀ R]
  constructor
  · intro h
    refine ⟨(s/level d)⁻¹ • x,?_,by dsimp only; rw [smul_inv_smul₀ A.ne']⟩
    rw [mem_cube,norm_smul,Real.norm_of_nonneg (inv_pos.mpr A).le,inv_mul_le_iff₀ A]
    field_simp
    nlinarith
  · rintro ⟨y,hy,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg A.le]
    have yn := (mem_cube y).mp hy
    field_simp
    exact yn

theorem dilate_moment (g : (Fin d → ℝ) → ℝ) (k : ℕ)
    (hk : ∀ (r : ℝ), 0<r → ∀ x, g (r • x)=r^k*g x) {r : ℝ} (hr : 0<r) :
    (∫ x in r • cube d, g x) = r^(d+k)*(∫ x in cube d, g x) := by
  have H := Measure.setIntegral_comp_smul_of_pos volume g (cube d) hr
  simp_rw [hk r hr] at H
  rw [integral_const_mul,smul_eq_mul,Module.finrank_pi,Fintype.card_fin] at H
  rw [pow_add,mul_assoc,H,mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]

/-- Fubini across the entire positive ray. The higher gamma moment controls integrability. -/
theorem weight_moment (g : (Fin d → ℝ) → ℝ) (k : ℕ)
    (cg : Continuous g) (ng : ∀ x, 0≤g x)
    (hk : ∀ (r : ℝ), 0<r → ∀ x, g (r • x)=r^k*g x) :
    Integrable (fun x => g x * weight x) ∧
    (∫ x, g x * weight x) = ((d+k).factorial:ℝ) * ((∫ x in cube d, g x)/(level d)^(d+k)) := by
  let μ := positiveRay
  let ν := (volume : Measure (Fin d → ℝ))
  let S := {z : ℝ × (Fin d → ℝ) | exp (-z.1) ≤ weight z.2}
  let H := S.indicator (fun z => exp (-z.1)*g z.2)
  have ms : MeasurableSet S := measurableSet_le (by fun_prop)
    (show Continuous (fun z : ℝ × (Fin d → ℝ) => weight z.2) by unfold weight; fun_prop).measurable
  have mh : Measurable H := Measurable.indicator (by fun_prop) ms
  have hn (z) : ‖H z‖ = H z := Real.norm_of_nonneg
    (Set.indicator_nonneg (fun z _ => mul_nonneg (exp_pos _).le (ng z.2)) _)
  have eq (s : ℝ) (hs : 0<s) :
      (fun x => H (s,x)) = ((s / level d) • cube d).indicator (fun y => exp (-s)*g y) := by
    funext x
    by_cases h : exp (-s)≤weight x
    · simp [H,S,Set.indicator,h,(cutoff hs x).mp h]
    · simp [H,S,Set.indicator,h,mt (cutoff hs x).mpr h]
  have L := (gamma_level d).1
  let C := (∫ x in cube d,g x)/(level d)^(d+k)
  have left (s : ℝ) (hs : 0<s) : (∫ x,H (s,x) ∂ν)=gammaTerm (d+k) s * C := by
    rw [eq s hs,integral_indicator ((compact_cube _).smul _).measurableSet,integral_const_mul,
      dilate_moment g k hk (div_pos hs L),div_pow]
    unfold gammaTerm C
    ring
  have right (x : Fin d → ℝ) : (∫ s,H (s,x) ∂μ) = g x * weight x := by
    have rep (s : ℝ) : H (s,x)=({r : ℝ | 1*exp (-r)≤weight x}.indicator (fun r=>exp (-r)) s)*g x := by
      by_cases h : exp (-s)≤weight x <;> simp [H,S,Set.indicator,h]
    simp_rw [rep]
    rw [integral_mul_const,cutoff_integral (v:=weight x) one_pos (exp_pos _).le (weight_le x),div_one,mul_comm]
  have pos : ∀ᵐ s ∂μ, 0<s := ae_restrict_mem measurableSet_Ioi
  have hi : Integrable H (μ.prod ν) := by
    apply (integrable_prod_iff mh.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [pos] with s hs
      rw [eq s hs,integrable_indicator_iff ((compact_cube _).smul _).measurableSet]
      exact (continuous_const.mul cg).continuousOn.integrableOn_compact ((compact_cube _).smul _)
    · simp_rw [hn]
      apply ((gamma_integrable (d+k)).mul_const C).congr
      filter_upwards [pos] with s hs using (left s hs).symm
  constructor
  · simpa only [right] using hi.integral_prod_right
  · have sw := (integral_prod_symm H hi).symm.trans (integral_prod H hi)
    simp_rw [right] at sw
    rw [integral_congr_ae (f:=fun s => ∫ x,H (s,x) ∂ν) (g:=fun s => gammaTerm (d+k) s * C)
      (by filter_upwards [pos] with s hs using left s hs),integral_mul_const,gamma_eval] at sw
    exact sw

end IsotropicRadius.Cubical
