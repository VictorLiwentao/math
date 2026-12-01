module

public import SolvedProblems.SharpRadiusLevels
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace
variable {d : ℕ} {f : Space d→ℝ}

theorem cutoff_integral {m v : ℝ} (hm : 0<m) (hv : 0≤v) (hvm : v≤m) :
    (∫ s,{r : ℝ | m*exp (-r)≤v}.indicator (fun r=>exp (-r)) s ∂positiveRay)=v/m := by
  rcases hv.eq_or_lt with rfl|hv
  · have emp : {r : ℝ | m*exp (-r)≤0}=∅ := by ext r;simp [not_le.mpr (mul_pos hm (exp_pos _))]
    simp [emp]
  let c:= -log (v/m)
  have c0 : 0≤c := neg_nonneg.mpr (log_nonpos (div_pos hv hm).le ((div_le_one hm).mpr hvm))
  have eq : {r : ℝ | m*exp (-r)≤v}=Ici c := by
    ext r;change m*exp (-r)≤v ↔ -log (v/m)≤r
    rw [mul_comm,←le_div_iff₀ hm,←exp_log (div_pos hv hm),exp_le_exp,log_exp];constructor <;> intro p <;> linarith
  rw [eq,integral_indicator measurableSet_Ici]
  change (∫ s,exp (-s) ∂(volume.restrict (Ioi 0)).restrict (Ici c))=_
  rw [Measure.restrict_restrict measurableSet_Ici]
  have it : (∫ s in Ici c ∩ Ioi 0,exp (-s))=exp (-c) := by
    rcases c0.eq_or_lt with e|h
    · rw [←e,inter_eq_right.mpr Ioi_subset_Ici_self,integral_exp_neg_Ioi]
    · have inc : Ici c⊆Ioi (0:ℝ) := fun x hx=>h.trans_le hx
      rw [inter_eq_left.mpr inc,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  rw [it]
  simp [c,Real.exp_log (div_pos hv hm)]

/-- Layer cake after an exponential reparametrization of the level. The truncation by a closed
ball permits arbitrary continuous test functions, including unbounded directional squares. -/
theorem level_integral (hf : IsotropicDensity d f) (R : ℝ) {g : Space d→ℝ} (cg : Continuous g) :
    (∫ s, exp (-s)*(∫ x in K f R s,g x) ∂positiveRay)=
    (∫ x in closedBall 0 R, g x*f x)/f 0 := by
  let ν:=(volume : Measure (Space d)).restrict (closedBall 0 R)
  let μ:=positiveRay
  let S:={z : ℝ×Space d | f 0*exp (-z.1)≤f z.2}
  let H:=S.indicator (fun z=>exp (-z.1)*g z.2)
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) (hf.measurable.comp measurable_snd)
  have ie : Integrable (fun s : ℝ=>exp (-s)) μ := by
    have h:=gamma_integrable 0
    simpa only [gammaTerm,pow_zero,mul_one] using (show Integrable (fun s=>gammaTerm 0 s) μ from h)
  have ig : Integrable g ν := cg.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  have hi : Integrable H (μ.prod ν) := (ie.mul_prod ig).indicator ms
  have left (s : ℝ) : (∫ x,H (s,x) ∂ν)=exp (-s)*(∫ x in K f R s,g x) := by
    let B:={x : Space d | f 0*exp (-s)≤f x}
    have mb : MeasurableSet B := measurableSet_le measurable_const hf.measurable
    change (∫ x,H (s,x) ∂ν)=_
    have eq (x) : H (s,x)=B.indicator (fun y=>exp (-s)*g y) x := by
      by_cases h:f 0*exp (-s)≤f x <;> simp [H,S,B,Set.indicator,h]
    simp_rw [eq]
    rw [integral_indicator mb]
    change (∫ x,exp (-s)*g x ∂(volume.restrict (closedBall 0 R)).restrict B)=_
    rw [Measure.restrict_restrict mb,integral_const_mul]
    rw [show B ∩ closedBall 0 R=K f R s from Set.inter_comm ..] 
  have right (x : Space d) : (∫ s,H (s,x) ∂μ)=g x*f x/f 0 := by
    have eq (s : ℝ) : H (s,x)=({r : ℝ | f 0*exp (-r)≤f x}.indicator (fun r=>exp (-r)) s)*g x := by
      by_cases h:f 0*exp (-s)≤f x <;> simp [H,S,Set.indicator,h]
    simp_rw [eq]
    rw [integral_mul_const,cutoff_integral hf.mode_pos (hf.nonneg x) (hf.mode x)];ring
  have sw := (integral_prod H hi).symm.trans (integral_prod_symm H hi)
  simp_rw [left,right] at sw
  rw [integral_div] at sw
  exact sw

end IsotropicRadius
