module

public import SolvedProblems.HeavyTailRenyiObstruction
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section
namespace PowerTail
open Real Set MeasureTheory

/-- Finite lower divergence at a prescribed value, including the relative Shannon endpoint. -/
structure Prescribed {E : Type*} [MeasurableSpace E] (ν : Measure E) (p d : ℝ) (u : E→ℝ) : Prop where
  measurable : Measurable u
  nonnegative : ∀x,0≤u x
  integrable : Integrable u ν
  normalized : (∫x,u x ∂ν)=1
  power_integrable : p≠1 → Integrable (fun x=>(u x)^p) ν
  entropy_integrable : p=1 → Integrable (fun x=>u x*log (u x)) ν
  prescribed : divergence p ν u=d

def posSet {E : Type*} (u : E→ℝ) := {x | 0<u x}

theorem support_mass {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {p d : ℝ} (hp : 0<p) {u : E→ℝ} (H : Prescribed ν p d u) :
    exp (-d)≤ν.real (posSet u) := by
  let A:=posSet u
  let m:=ν.real A
  have out {x : E} (hx : x∉A) : u x=0:=le_antisymm (not_lt.mp hx) (H.nonnegative x)
  have restrict (F : ℝ→ℝ) (z : F 0=0) : (∫x in A,F (u x) ∂ν)=∫x,F (u x) ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [out hx,z])
  have total : (∫x in A,u x ∂ν)=1 := (restrict id rfl).trans H.normalized
  have pos : ν A≠0 := by
    intro h;rw [Measure.restrict_eq_zero.mpr h] at total;simp at total
  have mp : 0<m := ENNReal.toReal_pos pos (measure_ne_top _ _)
  have ae : ∀ᵐ x ∂ν.restrict A,u x∈Ici (0:ℝ):=Filter.Eventually.of_forall H.nonnegative
  have av : (⨍x in A,u x ∂ν)=m⁻¹ := by rw [setAverage_eq,total];simp [m]
  suffices hd : -log m≤d by
    change exp (-d)≤m
    exact (Real.exp_le_exp.mpr (by linarith : -d≤log m)).trans_eq (Real.exp_log mp)
  by_cases eq:p=1
  · have j:=Real.convexOn_mul_log.map_set_average_le continuous_mul_log.continuousOn isClosed_Ici
      pos (measure_ne_top _ _) ae H.integrable.integrableOn (H.entropy_integrable eq).integrableOn
    rw [av,setAverage_eq,restrict (fun t=>t*log t) (by simp)] at j
    have hd : logMoment ν u=d := by simpa [divergence,eq] using H.prescribed
    change m⁻¹*log m⁻¹≤m⁻¹*logMoment ν u at j
    rw [Real.log_inv,hd] at j;exact le_of_mul_le_mul_left j (inv_pos.mpr mp)
  · let M:=moment ν u p
    have pi:=H.power_integrable eq
    have peq:=restrict (fun t=>t^p) (Real.zero_rpow hp.ne')
    have am : (⨍x in A,(u x)^p ∂ν)=m⁻¹*M := by rw [setAverage_eq,peq];rfl
    have Mpos : 0<M := by
      apply (integral_pos_iff_support_of_nonneg (fun x=>Real.rpow_nonneg (H.nonnegative x) p) pi).mpr
      apply pos_iff_ne_zero.mpr
      convert pos using 2
      ext x
      simp only [Function.mem_support,posSet,A,mem_setOf_eq]
      exact ⟨fun e=>lt_of_le_of_ne (H.nonnegative x) (fun z=>e (by rw [←z,Real.zero_rpow hp.ne'])),
        fun e=>(Real.rpow_pos_of_pos e p).ne'⟩
    have hd : log M=d*(p-1) := by
      have f:=H.prescribed;rw [divergence,if_neg eq] at f
      exact (div_eq_iff (sub_ne_zero.mpr eq)).mp f
    have leftlog : log ((m⁻¹)^p)= -log m*p := by rw [Real.log_rpow (inv_pos.mpr mp),Real.log_inv];ring
    have rightlog : log (m⁻¹*M)= -log m+d*(p-1) := by rw [Real.log_mul (inv_ne_zero mp.ne') Mpos.ne',Real.log_inv,hd]
    rcases lt_or_gt_of_ne eq with low|high
    · have j:=(Real.concaveOn_rpow hp.le low.le).le_map_set_average (Real.continuous_rpow_const hp.le).continuousOn
        isClosed_Ici pos (measure_ne_top _ _) ae H.integrable.integrableOn pi.integrableOn
      rw [av,am] at j
      have l:=Real.log_le_log (mul_pos (inv_pos.mpr mp) Mpos) j
      rw [leftlog,rightlog] at l
      nlinarith [mul_pos_of_neg_of_neg (show p-1<0 by linarith) (show p-1<0 by linarith)]
    · have j:=(convexOn_rpow high.le).map_set_average_le (Real.continuous_rpow_const hp.le).continuousOn
        isClosed_Ici pos (measure_ne_top _ _) ae H.integrable.integrableOn pi.integrableOn
      rw [av,am] at j
      have l:=Real.log_le_log (Real.rpow_pos_of_pos (inv_pos.mpr mp) p) j
      rw [leftlog,rightlog] at l
      by_contra! neg;nlinarith [mul_pos (sub_pos.mpr high) (sub_pos.mpr neg)]

end PowerTail
