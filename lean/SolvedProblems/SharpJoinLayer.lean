module

public import SolvedProblems.SharpBeta
public import SolvedProblems.SharpExpEquality

/-! Moments of compactly supported cubical power profiles. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Join
open MeasureTheory Real Set Cubical Power
open scoped Pointwise RealInnerProductSpace
variable {d m : ℕ}

def gauge (q : ℝ) (x : Fin d → ℝ) := ‖x‖ / radius / q
def weight (m : ℕ) (q : ℝ) (x : Fin d → ℝ) := max (1 - gauge q x) 0 ^ m

theorem weight_bounds (m : ℕ) {q : ℝ} (hq : 0<q) (x : Fin d → ℝ) :
    0≤weight m q x ∧ weight m q x≤1 := by
  have h : 0≤gauge q x := div_nonneg (div_nonneg (norm_nonneg _) radius_pos.le) hq.le
  exact ⟨pow_nonneg (le_max_right _ _) _,pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)⟩

theorem in_cube {q : ℝ} (hq : 0<q) (x : Fin d → ℝ) :
    gauge q x ≤ 1 ↔ x ∈ q • cube d := by
  have R := radius_pos
  rw [gauge,div_le_iff₀ hq,one_mul,div_le_iff₀ R]
  constructor
  · intro h
    refine ⟨q⁻¹ • x,?_,smul_inv_smul₀ hq.ne' x⟩
    rwa [mem_cube,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hq).le,inv_mul_le_iff₀ hq]
  · rintro ⟨y,hy,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact mul_le_mul_of_nonneg_left ((mem_cube y).mp hy) hq.le

theorem cutoff (hm : 0<m) {q s : ℝ} (hq : 0<q) (hs : 0<s) (x : Fin d → ℝ) :
    exp (-s) ≤ weight m q x ↔ x ∈ (q * u m s) • cube d := by
  have hu := (u_mem hm hs).1
  have E : exp (-s) = exp (-(s/m))^m := by
    rw [← Real.exp_nat_mul,show (m:ℝ)*-(s/m) = -s by field_simp]
  rw [E,weight,pow_le_pow_iff_left₀ (exp_pos _).le (le_max_right _ _) hm.ne',
    le_max_iff,or_iff_left (not_le.mpr (exp_pos _)),← in_cube (mul_pos hq hu),
    gauge,gauge,div_le_iff₀ (mul_pos hq hu),one_mul,le_sub_comm,div_le_iff₀ hq,mul_comm q]
  rfl

theorem weight_moment (hm : 0<m) {q : ℝ} (hq : 0<q) (g : (Fin d → ℝ) → ℝ) (k : ℕ)
    (cg : Continuous g) (ng : ∀ x, 0≤g x)
    (hk : ∀ (r : ℝ), 0<r → ∀ x, g (r • x)=r^k*g x) :
    Integrable (fun x => g x * weight m q x) ∧
    (∫ x, g x * weight m q x) = moment m (d+k) * ((∫ x in cube d, g x)*q^(d+k)) := by
  let μ := positiveRay
  let ν := (volume : Measure (Fin d → ℝ))
  let S := {z : ℝ × (Fin d → ℝ) | exp (-z.1) ≤ weight m q z.2}
  let H := S.indicator (fun z => exp (-z.1)*g z.2)
  have ms : MeasurableSet S := measurableSet_le (by fun_prop)
    (show Continuous (fun z : ℝ × (Fin d → ℝ) => weight m q z.2) by unfold weight gauge; fun_prop).measurable
  have mh : Measurable H := Measurable.indicator (by fun_prop) ms
  have hn (z) : ‖H z‖ = H z := Real.norm_of_nonneg
    (Set.indicator_nonneg (fun z _ => mul_nonneg (exp_pos _).le (ng z.2)) _)
  have eq (s : ℝ) (hs : 0<s) :
      (fun x => H (s,x)) = ((q * u m s) • cube d).indicator (fun y => exp (-s)*g y) := by
    funext x
    by_cases h : exp (-s)≤weight m q x
    · simp [H,S,Set.indicator,h,(cutoff hm hq hs x).mp h]
    · simp [H,S,Set.indicator,h,mt (cutoff hm hq hs x).mpr h]

  let C := (∫ x in cube d,g x)*q^(d+k)
  have left (s : ℝ) (hs : 0<s) : (∫ x,H (s,x) ∂ν)=beta m (d+k) s * C := by
    rw [eq s hs,integral_indicator ((compact_cube _).smul _).measurableSet,integral_const_mul,
      dilate_moment g k hk (mul_pos hq (u_mem hm hs).1),mul_pow]
    unfold beta C
    ring
  have right (x : Fin d → ℝ) : (∫ s,H (s,x) ∂μ) = g x * weight m q x := by
    have rep (s : ℝ) : H (s,x)=({r : ℝ | 1*exp (-r)≤weight m q x}.indicator (fun r=>exp (-r)) s)*g x := by
      by_cases h : exp (-s)≤weight m q x <;> simp [H,S,Set.indicator,h]
    simp_rw [rep]
    rw [integral_mul_const,cutoff_integral (v:=weight m q x) one_pos (weight_bounds m hq x).1 (weight_bounds m hq x).2,div_one,mul_comm]
  have pos : ∀ᵐ s ∂μ, 0<s := ae_restrict_mem measurableSet_Ioi
  have hi : Integrable H (μ.prod ν) := by
    apply (integrable_prod_iff mh.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [pos] with s hs
      rw [eq s hs,integrable_indicator_iff ((compact_cube _).smul _).measurableSet]
      exact (continuous_const.mul cg).continuousOn.integrableOn_compact ((compact_cube _).smul _)
    · simp_rw [hn]
      apply ((beta_int hm (d+k)).mul_const C).congr
      filter_upwards [pos] with s hs using (left s hs).symm
  constructor
  · simpa only [right] using hi.integral_prod_right
  · have sw := (integral_prod_symm H hi).symm.trans (integral_prod H hi)
    simp_rw [right] at sw
    rw [integral_congr_ae (f:=fun s => ∫ x,H (s,x) ∂ν) (g:=fun s => beta m (d+k) s * C)
      (by filter_upwards [pos] with s hs using left s hs),integral_mul_const] at sw
    exact sw

end IsotropicRadius.Join
