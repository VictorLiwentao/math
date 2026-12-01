module

public import SolvedProblems.InformationWassersteinBound

@[expose] public section
noncomputable section
namespace InformationTransport
open scoped NNReal
open MeasureTheory ProbabilityTheory Real Set
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]

theorem integrable_test {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    {X : Ω→ℝ} (mx : Measurable X) : Integrable (fun u=>f (X u)) m := by
  apply (integrable_const (C+|f 0|)).mono' (lip.continuous.measurable.comp mx).aestronglyMeasurable
  filter_upwards with u
  have h:=dist_triangle (f (X u)) (f 0) 0
  have hh:=h.trans (add_le_add (cap (X u) 0) (le_refl (dist (f 0) 0)))
  simpa [Real.dist_eq,Real.norm_eq_abs] using hh

theorem square_first {D : Ω→ℝ} (mD : Measurable D) (cost : Integrable (fun x=>(D x)^2) m) :
    (∫x,|D x| ∂m)≤sqrt (∫x,(D x)^2 ∂m) := by
  have lp : MemLp (fun x=>|D x|) 2 m := (memLp_two_iff_integrable_sq (continuous_abs.measurable.comp mD).aestronglyMeasurable).mpr (by simpa using cost)
  have H:=variance_nonneg (fun x=>|D x|) m
  rw [variance_eq_sub lp] at H
  apply Real.le_sqrt_of_sq_le;simpa using (sub_nonneg.mp H)

theorem integral_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    (a : ℝ) (ha : 0≤a) {X Y : Ω→ℝ} (mx : Measurable X) (my : Measurable Y)
    (cost : Integrable (fun u=>(Y u-X u)^2) m) :
    |(∫u,f (a*X u) ∂m)-(∫u,f (a*Y u) ∂m)|≤L*a*sqrt (∫u,(Y u-X u)^2 ∂m) := by
  let D:=fun u=>Y u-X u
  have md : Measurable D:=my.sub mx
  have lp : MemLp D 2 m := (memLp_two_iff_integrable_sq md.aestronglyMeasurable).mpr cost
  have int : Integrable (fun u=>|D u|) m := (lp.integrable (by norm_num)).abs
  have i1:=integrable_test lip cap (measurable_const.mul mx) (m:=m) (X:=fun u=>a*X u)
  have i2:=integrable_test lip cap (measurable_const.mul my) (m:=m) (X:=fun u=>a*Y u)
  have cmp (u : Ω) : ‖f (a*X u)-f (a*Y u)‖≤(L:ℝ)*a*|D u| := by
    have h:=lip.dist_le_mul (a*X u) (a*Y u)
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg ha,abs_sub_comm (X u) (Y u)] at h
    simpa [D,Real.norm_eq_abs,mul_assoc] using h
  rw [←integral_sub i1 i2,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ((i1.sub i2).norm) (int.const_mul ((L:ℝ)*a)) cmp).trans
  rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (square_first md cost) (mul_nonneg L.coe_nonneg ha)

theorem coupling_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    (a : ℝ) (ha : 0≤a) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {jointLaw : Measure (ℝ×ℝ)}
    (H : Marginals jointLaw μ ν) (int : Integrable cost jointLaw) {b : ℝ} (B : (∫z,cost z ∂jointLaw)≤b) :
    |(∫x,f (a*x) ∂μ)-(∫y,f (a*y) ∂ν)|≤L*a*sqrt b := by
  haveI : IsProbabilityMeasure jointLaw := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (H.1.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  have m : Measurable (fun x : ℝ=>f (a*x)):=lip.continuous.measurable.comp (measurable_const.mul measurable_id)
  rw [←H.1,←H.2,integral_map measurable_fst.aemeasurable m.aestronglyMeasurable,integral_map measurable_snd.aemeasurable m.aestronglyMeasurable]
  exact (integral_gap lip cap a ha measurable_fst measurable_snd int).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt B) (mul_nonneg L.coe_nonneg ha))

end InformationTransport
