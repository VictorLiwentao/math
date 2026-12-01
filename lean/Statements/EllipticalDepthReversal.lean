module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section

section
namespace DiameterDiskDepth
open Set MeasureTheory Real Filter
open scoped ENNReal
def window : Set ℝ := Icc (-π) π
def angular : Measure ℝ := (ENNReal.ofReal (2*π))⁻¹ • volume.restrict window
instance : IsProbabilityMeasure angular where
  measure_univ := by
    rw [angular,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,window,Real.volume_Icc,sub_neg_eq_add,←two_mul]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
theorem angular_real {s : Set ℝ} (h : MeasurableSet s) :
    angular.real s = volume.real (s∩window)/(2*π) := by
  rw [measureReal_def,angular,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply h,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity)]
  simp only [measureReal_def,div_eq_mul_inv,mul_comm]
theorem angular_interval {u v : ℝ} (le : u≤v) (lo : -π≤u) (hi : v≤π) :
    angular.real (Icc u v)=(v-u)/(2*π) := by
  rw [angular_real measurableSet_Icc,window,inter_eq_left.mpr (Icc_subset_Icc lo hi),measureReal_def,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr le)]
theorem cap (t : ℝ) (ht : t∈Icc (0:ℝ) π) :
    angular.real {x : ℝ | cos t≤cos x}=t/π := by
  have eq : {x : ℝ | cos t≤cos x} ∩ window=Icc (-t) t := by
    ext x
    have hcos : cos |x| = cos x := by rcases abs_choice x with h|h <;> simp [h]
    constructor
    · rintro ⟨cx,hx⟩
      have ax : |x|∈Icc (0:ℝ) π := ⟨abs_nonneg _,abs_le.mpr hx⟩
      have : |x|≤t := (strictAntiOn_cos.le_iff_ge ht ax).mp (by simpa [hcos] using cx)
      exact abs_le.mp this
    · intro hx
      have ax := abs_le.mpr hx
      exact ⟨(cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ht.2 ax).trans_eq hcos,
        ⟨by linarith [hx.1,ht.2],hx.2.trans ht.2⟩⟩
  rw [angular_real (measurableSet_le measurable_const continuous_cos.measurable),eq,
    measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [ht.1])]
  field_simp; ring

theorem cosine_tail {s : ℝ} (lo : -1≤s) (hi : s≤1) :
    angular.real {x : ℝ | s≤cos x}=arccos s/π := by
  simpa [cos_arccos lo hi] using cap (arccos s) ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem cos_singleton_null (s : ℝ) : angular {x : ℝ | cos x=s}=0 := by
  have sub : {x : ℝ | cos x=s} ∩ window ⊆ {arccos s,-arccos s} := by
    rintro x ⟨eq,hx⟩
    change cos x=s at eq
    have hcos : cos |x| = cos x := by rcases abs_choice x with h|h <;> simp [h]
    have absEq : arccos s=|x| := by rw [←eq,←hcos,arccos_cos (abs_nonneg _) (abs_le.mpr hx)]
    rcases abs_choice x with h|h
    · exact Or.inl (absEq.trans h).symm
    · exact Or.inr (by change x = -arccos s; rw [absEq,h,neg_neg])
  rw [angular,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_eq_fun continuous_cos.measurable measurable_const),
    measure_mono_null sub ((Set.Finite.insert _ (Set.finite_singleton _)).measure_zero volume),mul_zero]

theorem cosine_open_tail {s : ℝ} (lo : -1≤s) (hi : s≤1) :
    angular.real {x : ℝ | s<cos x}=arccos s/π := by
  rw [←cosine_tail lo hi]; apply measureReal_congr
  have non : ∀ᵐ x ∂angular, cos x≠s := by rw [ae_iff]; simpa using cos_singleton_null s
  filter_upwards [non] with x h
  exact propext (lt_iff_le_and_ne.trans (and_iff_left h.symm))

theorem cosine_midtail {s : ℝ} (lo : 0≤s) (hi : s≤1) :
    1/2-s/2≤angular.real {x : ℝ | s<cos x} := by
  rw [cosine_open_tail (by linarith) hi,Real.arccos]
  have bound := mul_le_sin (arcsin_nonneg.mpr lo) (arcsin_le_pi_div_two s)
  rw [sin_arcsin (by linarith) hi] at bound
  apply (le_div_iff₀ pi_pos).mpr
  field_simp [pi_ne_zero] at bound
  nlinarith
theorem cosine_left_tail {s : ℝ} (lo : 0≤s) (hi : s≤1) :
    angular.real {x : ℝ | cos x < -s} = angular.real {x : ℝ | s<cos x} := by
  have eq : {x : ℝ | cos x < -s} = {x : ℝ | -s≤cos x}ᶜ := by ext; simp
  rw [eq,probReal_compl_eq_one_sub (measurableSet_le measurable_const continuous_cos.measurable),cosine_tail (by linarith) (by linarith),
    cosine_open_tail (by linarith) hi,arccos_neg]
  field_simp; ring

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real Topology Filter
open scoped ENNReal
/-- A rational distribution function on squared radii. Its density stays positive
at zero and concentrates on a prescribed circle as the integer order increases. -/
def concentration (k : ℕ) : ℝ := (2:ℝ)^k
def scaleCDF (k : ℕ) (q : ℝ) := ((1+q)^k-1)/((1+q)^k+concentration k)
def scalePDF (k : ℕ) (q : ℝ) := k*(1+q)^(k-1)*(1+concentration k)/((1+q)^k+concentration k)^2
def scaleQuantile (k : ℕ) (y : ℝ) := ((1+concentration k*y)/(1-y))^((k:ℝ)⁻¹)-1

theorem conc_pos (k : ℕ) : 0<concentration k := by unfold concentration; positivity
theorem cdf_deriv (k : ℕ) {q : ℝ} (hq : 0≤q) : HasDerivAt (scaleCDF k) (scalePDF k q) q := by
  have p : HasDerivAt (fun t : ℝ => (1+t)^k) (k*(1+q)^(k-1)) q := by
    simpa using ((hasDerivAt_id q).const_add 1).fun_pow k
  have den : 0<(1+q)^k+concentration k := add_pos_of_nonneg_of_pos (pow_nonneg (by linarith) _) (conc_pos k)
  have h := (p.sub_const 1).div (p.add_const (concentration k)) den.ne'
  convert h using 1
  · rfl
  · unfold scalePDF; ring

theorem scalePDF_pos {k : ℕ} (hk : 0<k) {q : ℝ} (hq : 0≤q) : 0<scalePDF k q := by
  have K := conc_pos k
  unfold scalePDF; positivity

theorem cdf_range {k : ℕ} (hk : 0<k) {q : ℝ} (hq : 0<q) : scaleCDF k q∈Ioo (0:ℝ) 1 := by
  have a : 1<(1+q)^k := one_lt_pow₀ (by linarith) hk.ne'
  have h := conc_pos k
  have den : 0<(1+q)^k+concentration k := by linarith
  exact ⟨div_pos (sub_pos.mpr a) den,(div_lt_one den).mpr (by linarith)⟩

theorem quantile_pos {k : ℕ} (hk : 0<k) {y : ℝ} (hy : y∈Ioo (0:ℝ) 1) : 0<scaleQuantile k y := by
  have den : 0<1-y := sub_pos.mpr hy.2
  have lo : 1<(1+concentration k*y)/(1-y) := (one_lt_div den).mpr (by linarith [mul_pos (conc_pos k) hy.1,hy.1])
  exact sub_pos.mpr (one_lt_rpow lo (by positivity))

theorem cdf_quantile {k : ℕ} (hk : 0<k) {y : ℝ} (hy : y∈Ioo (0:ℝ) 1) :
    scaleCDF k (scaleQuantile k y)=y := by
  have den := sub_pos.mpr hy.2
  have h := conc_pos k
  have num : 0<1+concentration k*y := by linarith [mul_pos h hy.1]
  have core : (1+scaleQuantile k y)^k=(1+concentration k*y)/(1-y) := by
    unfold scaleQuantile
    rw [show 1+(((1+concentration k*y)/(1-y))^((k:ℝ)⁻¹)-1)=((1+concentration k*y)/(1-y))^((k:ℝ)⁻¹) by ring,
      Real.rpow_inv_natCast_pow (div_pos num den).le hk.ne']
  unfold scaleCDF; rw [core]; field_simp [den.ne']; ring

theorem quantile_cdf {k : ℕ} (hk : 0<k) {q : ℝ} (hq : 0<q) :
    scaleQuantile k (scaleCDF k q)=q := by
  let A := (1+q)^k
  have ha : 0<A := pow_pos (by linarith) _
  have c := conc_pos k
  have den : A+concentration k≠0 := (add_pos ha c).ne'
  have core : (1+concentration k*scaleCDF k q)/(1-scaleCDF k q) = A := by
    apply (div_eq_iff (sub_pos.mpr (cdf_range hk hq).2).ne').2
    change 1+concentration k*((A-1)/(A+concentration k))=A*(1-(A-1)/(A+concentration k))
    field_simp [den]; ring
  unfold scaleQuantile; rw [core]; dsimp [A]
  rw [Real.pow_rpow_inv_natCast (by linarith) hk.ne']; ring

theorem quantile_integral {k : ℕ} (hk : 0<k) (f : ℝ→ℝ≥0∞) :
    (∫⁻ y in Ioo (0:ℝ) 1,f (scaleQuantile k y)) =
    ∫⁻ q in Ioi (0:ℝ),ENNReal.ofReal (scalePDF k q)*f q := by
  have range : scaleCDF k '' Ioi (0:ℝ)=Ioo 0 1 := by
    ext y; constructor
    · rintro ⟨q,hq,rfl⟩; exact cdf_range hk hq
    · intro hy; exact ⟨scaleQuantile k y,quantile_pos hk hy,cdf_quantile hk hy⟩
  have inj : InjOn (scaleCDF k) (Ioi 0) := by
    intro a ha b hb eq
    rw [←quantile_cdf hk ha,←quantile_cdf hk hb,eq]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun q (hq : q∈Ioi (0:ℝ)) => (cdf_deriv k hq.le).hasDerivWithinAt) inj (fun y => f (scaleQuantile k y))
  rw [range] at h
  apply h.trans
  exact setLIntegral_congr_fun measurableSet_Ioi (fun q hq => by rw [quantile_cdf hk hq,abs_of_pos (scalePDF_pos hk hq.le)])

theorem quantile_concentrates {y : ℝ} (hy : y∈Ioo (0:ℝ) 1) : Tendsto (fun k => scaleQuantile k y) atTop (𝓝 1) := by
  have geo : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let A (k : ℕ) := ((1/2:ℝ)^k+y)/(1-y)
  have ay : 0<y/(1-y) := div_pos hy.1 (sub_pos.mpr hy.2)
  have lim : Tendsto A atTop (𝓝 (y/(1-y))) := by simpa [A] using (geo.add_const y).div_const (1-y)
  have rp := lim.rpow tendsto_inv_atTop_nhds_zero_nat (Or.inl ay.ne')
  have ev (k : ℕ) (hk : 0<k) : scaleQuantile k y=2*(A k)^((k:ℝ)⁻¹)-1 := by
    have eq : (1+concentration k*y)/(1-y) = (2:ℝ)^k*A k := by
      unfold concentration A
      rw [mul_div_assoc',mul_add,←mul_pow]; norm_num
    unfold scaleQuantile
    rw [eq,Real.mul_rpow (by positivity) (div_nonneg (add_nonneg (by positivity) hy.1.le) (sub_nonneg.mpr hy.2.le)),
      Real.pow_rpow_inv_natCast (by norm_num) hk.ne']
  apply Tendsto.congr' (show (fun k => 2*A k^((k:ℝ)⁻¹)-1) =ᶠ[atTop] fun k => scaleQuantile k y from
    (eventually_gt_atTop 0).mono (fun k hk => (ev k hk).symm))
  convert (rp.const_mul 2).sub_const 1 using 1 <;> norm_num

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real Filter Topology
open scoped ENNReal
abbrev Plane := ℝ×ℝ
abbrev seeds := ℝ×ℝ
def uniform01 : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
instance : IsProbabilityMeasure uniform01 where measure_univ := by simp [uniform01,Real.volume_Ioo]
def sampling : Measure seeds := uniform01.prod angular
instance : IsProbabilityMeasure sampling := by unfold sampling; infer_instance
def flowPoint (R : ℝ) (k : ℕ) (s : seeds) : Plane :=
  let r := R*√(scaleQuantile k s.1)
  (r*cos s.2,r*sin s.2)
def radialWeight (R : ℝ) (k : ℕ) (q : ℝ) := scalePDF k (q/R^2)/(π*R^2)
def square (z : Plane) := z.1^2+z.2^2
theorem radial_nonneg {k : ℕ} (hk : 0<k) {R q : ℝ} (hR : 0<R) (hq : 0≤q) : 0<radialWeight R k q :=
  div_pos (scalePDF_pos hk (div_nonneg hq (sq_nonneg _))) (mul_pos pi_pos (sq_pos_of_pos hR))
theorem radial_analytic {k : ℕ} {R q : ℝ} (hq : 0≤q) : AnalyticAt ℝ (radialWeight R k) q := by
  have pos : 0<(1+q/R^2)^k+concentration k := add_pos_of_nonneg_of_pos
    (pow_nonneg (by linarith [div_nonneg hq (sq_nonneg R)]) _) (conc_pos k)
  unfold radialWeight scalePDF
  fun_prop (disch := positivity)
theorem flow_meas (R : ℝ) (k : ℕ) : Measurable (flowPoint R k) := by unfold flowPoint scaleQuantile; fun_prop

theorem radius_integral {k : ℕ} (hk : 0<k) {R : ℝ} (hR : 0<R) (f : ℝ→ℝ≥0∞) :
    (∫⁻ y in Ioo (0:ℝ) 1, f (R*√(scaleQuantile k y))) =
    ∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (2*r/R^2*scalePDF k (r^2/R^2))*f r := by
  rw [quantile_integral hk (fun q => f (R*√q))]
  let g := fun r : ℝ => r^2/R^2
  have gder (r : ℝ) : HasDerivAt g (2*r/R^2) r := by
    simpa [g] using ((hasDerivAt_id r).fun_pow 2).div_const (R^2)
  have inv {r : ℝ} (hr : 0≤r) : R*√(g r)=r := by
    dsimp [g]; rw [sqrt_div (sq_nonneg _),sqrt_sq hr,sqrt_sq hR.le]; field_simp
  have im : g '' Ioi (0:ℝ) = Ioi 0 := by
    ext q; constructor
    · rintro ⟨r,hr,rfl⟩
      exact div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hR)
    · intro hq
      refine ⟨R*√q,mul_pos hR (sqrt_pos.mpr hq),?_⟩
      dsimp [g]; rw [mul_pow,sq_sqrt hq.le]; field_simp
  have inj : InjOn g (Ioi 0) := by
    intro r hr s hs eq
    calc r=R*√(g r) := (inv hr.le).symm
         _ = R*√(g s) := by rw [eq]
         _ = s := inv hs.le
  have sub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ => (gder r).hasDerivWithinAt) inj (fun q => ENNReal.ofReal (scalePDF k q)*f (R*√q))
  rw [im] at sub; apply sub.trans
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0 : 0<r := hr
  dsimp only
  change ENNReal.ofReal |2*r/R^2| *(ENNReal.ofReal (scalePDF k (g r))*f (R*√(g r))) = _
  rw [inv hr.le,abs_of_nonneg (by positivity : 0≤2*r/R^2),ENNReal.ofReal_mul (by positivity),mul_assoc]

/-- The integral of a planar test under the polar sampling parametrization. -/
theorem radial_integral {k : ℕ} (hk : 0<k) {R : ℝ} (hR : 0<R) (f : Plane→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s,f (flowPoint R k s) ∂sampling) =
    ∫⁻ z,ENNReal.ofReal (radialWeight R k (square z))*f z := by
  let inner (r : ℝ) := ∫⁻ t, f (r*cos t,r*sin t) ∂angular
  have polar : ∀ r,inner r = (ENNReal.ofReal (2*π))⁻¹ * ∫⁻ t in Ioo (-π) π,f (r*cos t,r*sin t) := by
    intro r
    unfold inner angular window; rw [lintegral_smul_measure]
    rw [←Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:= -π) (b:=π))]
    rfl
  have polarSq (r t : ℝ) : square (r*cos t,r*sin t)=r^2 := by
    unfold square; dsimp; rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  have m : Measurable (fun z : Plane => ENNReal.ofReal (radialWeight R k (square z))*f z) := by
    unfold radialWeight scalePDF square; fun_prop
  rw [sampling,lintegral_prod (fun s : seeds => f (flowPoint R k s)) (hf.comp (flow_meas R k)).aemeasurable]
  change (∫⁻ y in Ioo (0:ℝ) 1,inner (R*√(scaleQuantile k y)))=_
  rw [radius_integral hk hR inner,←lintegral_comp_polarCoord_symm]
  change _=∫⁻ z in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal z.1 *
    (ENNReal.ofReal (radialWeight R k (square (z.1*cos z.2,z.1*sin z.2)))*f (z.1*cos z.2,z.1*sin z.2))
  rw [Measure.volume_eq_prod ℝ ℝ,setLIntegral_prod _ (by exact (Measurable.mul (by fun_prop) (m.comp (by fun_prop))).aemeasurable)]
  apply setLIntegral_congr_fun measurableSet_Ioi; intro r hr
  dsimp only
  rw [polar]
  simp_rw [polarSq,←mul_assoc]
  rw [lintegral_const_mul (f:=fun y : ℝ => f (r*cos y,r*sin y)) _ (hf.comp (by fun_prop))]
  congr 1
  have hr0 : 0<r := hr
  have nn : 0≤2*r/R^2*scalePDF k (r^2/R^2) := mul_nonneg (by positivity) (scalePDF_pos hk (by positivity)).le
  rw [←ENNReal.ofReal_inv_of_pos (by positivity : 0<2*π),←ENNReal.ofReal_mul nn,←ENNReal.ofReal_mul hr.le]
  unfold radialWeight; congr 1; ring

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real
abbrev α : ℝ := 1/10000
def criterion (t x y : ℝ) := (x-t)*(y-t)+t^2
def event (r s t : ℝ) := {v : ℝ×ℝ | criterion t (r*cos v.1) (s*cos v.2)≤0}
def score (r s t : ℝ) := (angular.prod angular).real (event r s t)
theorem measurable_event (r s t : ℝ) : MeasurableSet (event r s t) := by
  apply measurableSet_le _ measurable_const
  unfold criterion; fun_prop
theorem rectangle (A B : Set ℝ) : (angular.prod angular).real (A×ˢB)=angular.real A*angular.real B := by
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]; rfl

theorem score_swap (r s t : ℝ) : score r s t=score s r t := by
  have h := congrArg (fun μ : Measure (ℝ×ℝ) => μ.real (event r s t)) (Measure.prod_swap (μ:=angular) (ν:=angular))
  rw [map_measureReal_apply measurable_swap (measurable_event ..)] at h
  have same : Prod.swap ⁻¹' event r s t = event s r t := by ext z; simp [event,criterion,mul_comm]
  rw [same] at h; exact h.symm
theorem inner_zero {t : ℝ} (ht : α≤t) : score α α t=0 := by
  have eq : event α α t=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    change (α*cos z.1-t)*(α*cos z.2-t)+t^2≤0 at h
    have lo (x) : α*cos x-t≤0 := by have hx:=cos_le_one x; dsimp [α] at ht ⊢; linarith
    have pos : 0<t := lt_of_lt_of_le (by norm_num : (0:ℝ)<α) ht
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (lo z.1) (lo z.2),sq_pos_of_pos pos]
  rw [score,eq,measureReal_empty]

theorem outer_upper : score 1 1 α≤1/2 := by
  let A := {z : ℝ | cos z<α}
  have mA : MeasurableSet A := measurableSet_lt continuous_cos.measurable measurable_const
  have sub : event 1 1 α ⊆ (A×ˢAᶜ) ∪ (Aᶜ×ˢA) := by
    intro z h
    change (1*cos z.1-α)*(1*cos z.2-α)+α^2≤0 at h
    simp only [one_mul] at h
    by_cases a : cos z.1<α <;> by_cases b : cos z.2<α
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a.le) (sub_nonpos.mpr b.le)]
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · have nn := mul_nonneg (sub_nonneg.mpr (le_of_not_gt a)) (sub_nonneg.mpr (le_of_not_gt b))
      exact ((add_pos_of_nonneg_of_pos nn (by norm_num : 0<α^2)).not_ge h).elim
  have bound := (measureReal_mono (μ:=angular.prod angular) sub).trans (measureReal_union_le ..)
  rw [rectangle,rectangle,probReal_compl_eq_one_sub mA] at bound
  unfold score; nlinarith [sq_nonneg (angular.real A-1/2)]

theorem mixed_upper :
    score α 1 α ≤ (1-(1/100)/π)*(1/2) := by
  let A := {x : ℝ | cos (1/100)≤cos x}
  let B := {x : ℝ | 0≤cos x}
  have large : 1-α<cos (1/100) := by
    have := one_sub_sq_div_two_le_cos (x:=(1/100:ℝ)); dsimp [α]; linarith
  have sub : event α 1 α⊆ Aᶜ×ˢB := by
    intro z h
    change (α*cos z.1-α)*(1*cos z.2-α)+α^2≤0 at h
    have neg : α*cos z.1-α≤0 := by have := cos_le_one z.1; dsimp [α]; linarith
    have pos : α<cos z.2 := by
      by_contra! no
      have nn := mul_nonneg_of_nonpos_of_nonpos neg (sub_nonpos.mpr no)
      simp only [one_mul] at h
      exact ((add_pos_of_nonneg_of_pos nn (by norm_num : 0<α^2)).not_ge h)
    refine ⟨?_,(by norm_num : (0:ℝ)<α).le.trans pos.le⟩
    intro ha
    have v : cos (1/100)≤cos z.1 := ha
    have small : 1-cos z.1<α := sub_lt_comm.mp (large.trans_le v)
    have rhs : (1-cos z.1)*(cos z.2-α)≤1-cos z.1 := by
      apply mul_le_of_le_one_right (sub_nonneg.mpr (cos_le_one _)); linarith [cos_le_one z.2,(by norm_num : (0:ℝ)<α)]
    have need : α≤(1-cos z.1)*(cos z.2-α) := by dsimp [α] at h ⊢; nlinarith
    linarith
  have bound := measureReal_mono (μ:=angular.prod angular) sub
  have probA : angular.real A=(1/100)/π := cap _ ⟨by norm_num,by linarith [pi_gt_three]⟩
  have probB : angular.real B=1/2 := by
    rw [show B={x : ℝ | cos (π/2)≤cos x} by simp [B],cap _ ⟨pi_div_two_pos.le,by linarith [pi_pos]⟩]; field_simp
  rw [rectangle,probReal_compl_eq_one_sub (show MeasurableSet A from measurableSet_le measurable_const continuous_cos.measurable),probA,probB] at bound
  exact bound

theorem mixed_lower : 1/2-3*α ≤score α 1 (2*α) := by
  let B := {z : ℝ | 6*α<cos z}
  have sub : univ×ˢB ⊆ event α 1 (2*α) := by
    intro z h
    have hcos : 6*α<cos z.2 := h.2
    change (α*cos z.1-2*α)*(1*cos z.2-2*α)+(2*α)^2≤0
    have b := mul_nonneg (sub_nonneg.mpr (cos_le_one z.1)) (sub_nonneg.mpr hcos.le)
    dsimp [α] at *; nlinarith [cos_le_one z.1]
  have le := measureReal_mono (μ:=angular.prod angular) sub
  rw [rectangle,probReal_univ,one_mul] at le
  have hB : 1/2-(6*α)/2≤angular.real B := cosine_midtail (by norm_num) (by norm_num)
  exact (by convert hB using 1 <;> ring : 1/2-3*α≤angular.real B).trans le

theorem outer_lower : 1/2-5*α ≤score 1 1 (2*α) := by
  let P := {z : ℝ | 5*α<cos z}
  let N := {z : ℝ | cos z< -(5*α)}
  have prod (x y : ℝ) (hx : 5*α<x) (hy : y< -(5*α)) : criterion (2*α) x y ≤0 := by
    unfold criterion
    have b := mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy.le)
    dsimp [α] at *; nlinarith
  have sub : (P×ˢN)∪(N×ˢP)⊆event 1 1 (2*α) := by
    intro z hz
    change criterion _ (1*cos z.1) (1*cos z.2)≤0
    simp only [one_mul]
    rcases hz with h|h
    · exact prod _ _ h.1 h.2
    · simpa [criterion,mul_comm] using prod _ _ h.2 h.1
  have dis : Disjoint (P×ˢN) (N×ˢP) := by
    apply disjoint_left.mpr; intro z hp hn
    have lhs : 5*α<cos z.1 := hp.1; have rhs : cos z.1< -(5*α) := hn.1
    dsimp [α] at *; linarith
  have le := measureReal_mono (μ:=angular.prod angular) sub
  have mN : MeasurableSet N := measurableSet_lt continuous_cos.measurable measurable_const
  have mP : MeasurableSet P := measurableSet_lt measurable_const continuous_cos.measurable
  have eq : angular.real N=angular.real P := cosine_left_tail (by norm_num) (by norm_num)
  rw [measureReal_union dis (mN.prod mP),rectangle,rectangle,eq] at le
  have lo : 1/2-(5*α)/2≤angular.real P := cosine_midtail (by norm_num) (by norm_num)
  apply le_trans _ le
  nlinarith only [lo,sq_nonneg (angular.real P-1/2)]

def lineDepth (t : ℝ) := (score α α t+score α 1 t+score 1 α t+score 1 1 t)/4
theorem line_reversal : lineDepth α < lineDepth (2*α) := by
  unfold lineDepth; rw [inner_zero le_rfl,inner_zero (by norm_num),score_swap 1 α,score_swap 1 α]
  have inv : (1/400:ℝ)<(1/100)/π := (lt_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  linarith [outer_upper,mixed_upper,outer_lower,mixed_lower]
end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open Set MeasureTheory Real Filter Topology
def squeezePlane (b : ℝ) (z : Plane) : Plane := (z.1,b*z.2)
def endpoint (R : ℝ) (k : ℕ) := squeezePlane ((k:ℝ)⁻¹) ∘ flowPoint R k
def endpointLaw (R : ℝ) (k : ℕ) := sampling.map (endpoint R k)
def diskTest (x : Plane) (z : Plane×Plane) : ℝ :=
  (z.1.1-x.1)*(z.2.1-x.1)+(z.1.2-x.2)*(z.2.2-x.2)
def covers (x : Plane) := {z : Plane×Plane | diskTest x z≤0}
def crossDepth (μ ν : Measure Plane) (x : Plane) := (μ.prod ν).real (covers x)
def sphericalDepth (μ : Measure Plane) := crossDepth μ μ
theorem endpoint_meas (R : ℝ) (k : ℕ) : Measurable (endpoint R k) :=
  (show Measurable (squeezePlane (k:ℝ)⁻¹) by unfold squeezePlane; fun_prop).comp (flow_meas ..)
instance (R : ℝ) (k : ℕ) : IsProbabilityMeasure (endpointLaw R k) := by
  unfold endpointLaw; exact (Measure.isProbabilityMeasure_map_iff (endpoint_meas ..).aemeasurable).2 inferInstance
theorem covers_meas (x : Plane) : MeasurableSet (covers x) := by apply measurableSet_le _ measurable_const; unfold diskTest; fun_prop

theorem endpoint_limit (R : ℝ) {s : seeds} (hs : s.1∈Ioo (0:ℝ) 1) :
    Tendsto (fun k => endpoint R k s) atTop (𝓝 (R*cos s.2,0)) := by
  have radial := (quantile_concentrates hs).sqrt.const_mul R
  have a := radial.mul_const (cos s.2)
  have b := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).mul (radial.mul_const (sin s.2))
  simpa [endpoint,flowPoint,squeezePlane] using a.prodMk_nhds b

theorem angles_preserve : MeasurePreserving (Prod.map (Prod.snd : seeds→ℝ) Prod.snd)
    (sampling.prod sampling) (angular.prod angular) := measurePreserving_snd.prod measurePreserving_snd
theorem angle_boundary_null {R S t : ℝ} (hS : 0<S) (ht : 0<t) :
    ∀ᵐ z ∂angular.prod angular, criterion t (R*cos z.1) (S*cos z.2)≠0 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (show Measurable (fun z : ℝ×ℝ => criterion t (R*cos z.1) (S*cos z.2)) by unfold criterion; fun_prop) measurable_const).compl)).mpr
  apply ae_of_all; intro x
  by_cases h : R*cos x=t
  · apply ae_of_all; intro y
    simp [criterion,h,ht.ne']
  · let c := (t-t^2/(R*cos x-t))/S
    have ne : ∀ᵐ y ∂angular,cos y≠c := by rw [ae_iff]; simpa using cos_singleton_null c
    filter_upwards [ne] with y hn
    intro eq; apply hn; unfold criterion at eq
    dsimp [c]; apply (eq_div_iff hS.ne').2; field_simp [sub_ne_zero.mpr h]; nlinarith

theorem cross_limit {R S t : ℝ} (hS : 0<S) (ht : 0<t) :
    Tendsto (fun k => crossDepth (endpointLaw R k) (endpointLaw S k) (t,t)) atTop (𝓝 (score R S t)) := by
  classical
  let μ := sampling.prod sampling
  let xy (k : ℕ) := Prod.map (endpoint R k) (endpoint S k)
  let X : seeds×seeds → ℝ×ℝ := Prod.map (Prod.snd : seeds→ℝ) Prod.snd
  let F (k : ℕ) := (xy k ⁻¹' covers (t,t)).indicator fun _ => (1:ℝ)
  let G := (X ⁻¹' event R S t).indicator fun _ => (1:ℝ)
  have meas (k) : MeasurableSet (xy k ⁻¹' covers (t,t)) :=
    (covers_meas _).preimage ((endpoint_meas _ k).prodMap (endpoint_meas _ k))
  have eq (k) : crossDepth (endpointLaw R k) (endpointLaw S k) (t,t)=∫ s,F k s ∂μ := by
    unfold crossDepth endpointLaw
    rw [Measure.map_prod_map _ _ (endpoint_meas ..) (endpoint_meas ..),map_measureReal_apply ((endpoint_meas ..).prodMap (endpoint_meas ..)) (covers_meas _)]
    exact (integral_indicator_one (meas k)).symm
  have eqG : score R S t = ∫ s,G s ∂μ := by
    change score R S t = ∫ s, (Prod.map (Prod.snd : seeds→ℝ) Prod.snd ⁻¹' event R S t).indicator (1 : seeds×seeds → ℝ) s ∂μ
    rw [integral_indicator_one ((measurable_event ..).preimage angles_preserve.measurable)]
    exact (show (angular.prod angular).real (event R S t)=_ from by
      rw [←angles_preserve.map_eq,map_measureReal_apply angles_preserve.measurable (measurable_event ..)])
  simp_rw [eq,eqG]
  have live : ∀ᵐ s ∂sampling,s.1∈Ioo (0:ℝ) 1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => (measurable_const.indicator (meas k)).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun s => (norm_indicator_le_norm_self ..).trans (by simp)) _
  have hi := angles_preserve.quasiMeasurePreserving.ae (angle_boundary_null (R:=R) hS ht)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae live,
    measurePreserving_snd.quasiMeasurePreserving.ae live,hi] with s h₁ h₂ ne
  have l := (endpoint_limit R h₁).prodMk_nhds (endpoint_limit S h₂)
  have cont : Continuous (diskTest (t,t)) := by unfold diskTest; fun_prop
  have val : Tendsto (fun k => diskTest (t,t) (xy k s)) atTop (𝓝 (criterion t (R*cos s.1.2) (S*cos s.2.2))) := by
    have calcLimit := cont.continuousAt.tendsto.comp l
    simpa [Function.comp_def,xy,diskTest,criterion,sub_mul,mul_sub,pow_two] using calcLimit
  change criterion t (R*cos s.1.2) (S*cos s.2.2)≠0 at ne
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne ne with lt|gt
  · filter_upwards [val.eventually (eventually_lt_nhds lt)] with k hk
    exact (indicator_of_mem (s:=X ⁻¹' event R S t) lt.le (fun _ => (1:ℝ))).trans (indicator_of_mem (s:=xy k ⁻¹' covers (t,t)) hk.le (fun _ => (1:ℝ))).symm
  · filter_upwards [val.eventually (eventually_gt_nhds gt)] with k hk
    exact (indicator_of_notMem (s:=X ⁻¹' event R S t) (not_le_of_gt gt) (fun _ => (1:ℝ))).trans
      (indicator_of_notMem (s:=xy k ⁻¹' covers (t,t)) (not_le_of_gt hk) (fun _ => (1:ℝ))).symm

end DiameterDiskDepth
end

section
namespace DiameterDiskDepth
open MeasureTheory Set Filter Real Topology
open scoped ENNReal
def ellipseSquare (b : ℝ) (z : Plane) := z.1^2+(z.2/b)^2
def ellipseWeight (k : ℕ) (R b q : ℝ) := b⁻¹ * radialWeight R k q

theorem squeeze_volume {b : ℝ} (hb : 0<b) :
    Measure.map (squeezePlane b) volume=ENNReal.ofReal b⁻¹ • volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  change Measure.map (Prod.map id (b*·)) (volume.prod volume)=_
  rw [←Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,Real.map_volume_mul_left hb.ne',
    abs_of_pos (inv_pos.mpr hb),Measure.prod_smul_right]

theorem endpoint_density {k : ℕ} (hk : 0<k) {R : ℝ} (hR : 0<R) :
    endpointLaw R k = volume.withDensity (fun z : Plane => ENNReal.ofReal (ellipseWeight k R (k:ℝ)⁻¹ (ellipseSquare (k:ℝ)⁻¹ z))) := by
  let b := (k:ℝ)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  apply Measure.ext_of_lintegral
  intro f hf
  let w (z : Plane) := ENNReal.ofReal (radialWeight R k (ellipseSquare b z))
  let G (z : Plane) := w z * f z
  have mw : Measurable w := by unfold w radialWeight ellipseSquare scalePDF; fun_prop
  have cm : Measurable (squeezePlane b) := by unfold squeezePlane; fun_prop
  have den : Measurable (fun z : Plane => ENNReal.ofReal (ellipseWeight k R b (ellipseSquare b z))) := by
    unfold ellipseWeight radialWeight ellipseSquare scalePDF; fun_prop
  rw [endpointLaw,lintegral_map hf (endpoint_meas R k),lintegral_withDensity_eq_lintegral_mul volume den hf]
  change (∫⁻ s, f (squeezePlane b (flowPoint R k s)) ∂sampling)=_
  rw [radial_integral hk hR (fun q => f (squeezePlane b q)) (hf.comp cm)]
  have same (z : Plane) : G (squeezePlane b z)=ENNReal.ofReal (radialWeight R k (square z))*f (squeezePlane b z) := by
    simp [G,w,ellipseSquare,squeezePlane,square,hb.ne']
  simp_rw [←same]
  rw [←lintegral_map (show Measurable G from mw.mul hf) cm,squeeze_volume hb,lintegral_smul_measure]
  change ENNReal.ofReal b⁻¹*(∫⁻ z,G z) = _
  rw [←lintegral_const_mul _ (show Measurable G from mw.mul hf)]
  apply lintegral_congr; intro z
  change ENNReal.ofReal b⁻¹*(w z*f z)=ENNReal.ofReal (b⁻¹*radialWeight R k (ellipseSquare b z))*f z
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),mul_assoc]

def mix (μ ν : Measure Plane) := (2:ℝ≥0∞)⁻¹ • (μ+ν)
instance (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (mix μ ν) where
  measure_univ := by simp [mix,←two_mul,ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)]

theorem mix_depth (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : Plane) :
    sphericalDepth (mix μ ν) x =
      (crossDepth μ μ x+crossDepth μ ν x+crossDepth ν μ x+crossDepth ν ν x)/4 := by
  unfold sphericalDepth crossDepth mix
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.add_prod,Measure.prod_add,Measure.prod_add]
  simp (disch := finiteness) only [measureReal_ennreal_smul_apply,measureReal_add_apply,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  ring

theorem mix_density {k : ℕ} (hk : 0<k) :
    ∃ g : ℝ→ℝ,(∀ q,0≤q → 0<g q ∧ AnalyticAt ℝ g q) ∧
    mix (endpointLaw α k) (endpointLaw 1 k) = volume.withDensity (fun z : Plane => ENNReal.ofReal (g (ellipseSquare (k:ℝ)⁻¹ z))) := by
  let b := (k:ℝ)⁻¹
  let g (q : ℝ) := (ellipseWeight k α b q+ellipseWeight k 1 b q)/2
  have hb : 0<b := by dsimp [b]; positivity
  have hp (R q : ℝ) (hR : 0<R) (hq : 0≤q) : 0<ellipseWeight k R b q :=
    mul_pos (inv_pos.mpr hb) (radial_nonneg hk hR hq)
  refine ⟨g,fun q hq => ⟨half_pos (add_pos (hp _ _ (by norm_num) hq) (hp _ _ zero_lt_one hq)),?_⟩,?_⟩
  · unfold g ellipseWeight; exact ((analyticAt_const.mul (radial_analytic hq)).add (analyticAt_const.mul (radial_analytic hq))).div_const
  · rw [mix,endpoint_density hk (by norm_num : (0:ℝ)<α),endpoint_density hk zero_lt_one]
    have m (R : ℝ) : Measurable (fun z : Plane => ENNReal.ofReal (ellipseWeight k R b (ellipseSquare b z))) := by
      unfold ellipseWeight radialWeight ellipseSquare scalePDF; fun_prop
    rw [←withDensity_add_left (m _),←withDensity_const,←withDensity_mul volume ((m _).add (m _)) measurable_const]
    congr 1; funext z
    have hq : 0 ≤ ellipseSquare b z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    change (ENNReal.ofReal _ + ENNReal.ofReal _) * (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal ((ellipseWeight k α b _ + ellipseWeight k 1 b _)/2)
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (add_nonneg (hp _ _ (by norm_num) hq).le (hp _ _ zero_lt_one hq).le),
      ENNReal.ofReal_add (hp _ _ (by norm_num) hq).le (hp _ _ zero_lt_one hq).le,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]; norm_num

theorem mixture_limit {t : ℝ} (ht : 0<t) :
    Tendsto (fun k => sphericalDepth (mix (endpointLaw α k) (endpointLaw 1 k)) (t,t)) atTop (𝓝 (lineDepth t)) := by
  simp_rw [mix_depth]
  exact ((((cross_limit (R:=α) (by norm_num : (0:ℝ)<α) ht).add (cross_limit zero_lt_one ht)).add
    (cross_limit (by norm_num : (0:ℝ)<α) ht)).add (cross_limit zero_lt_one ht)).div_const 4

/-- Strict increase of the diameter-disk depth along a ray of a genuine positive analytic
elliptical probability law. Its Lebesgue density is a function of the squared elliptical radius. -/
theorem elliptical_reversal :
    ∃ μ : Measure Plane,IsProbabilityMeasure μ ∧
    ∃ b : ℝ,0<b ∧ ∃ g : ℝ→ℝ,(∀ q,0≤q → 0<g q ∧ AnalyticAt ℝ g q) ∧
    (∀ z,0<g (ellipseSquare b z) ∧ AnalyticAt ℝ (fun z => g (ellipseSquare b z)) z) ∧
    μ=volume.withDensity (fun z => ENNReal.ofReal (g (ellipseSquare b z))) ∧
    ∃ x : Plane,x≠0 ∧ sphericalDepth μ x<sphericalDepth μ (2 • x) := by
  obtain ⟨k,hk,depth⟩ := ((eventually_gt_atTop 0).and
    ((mixture_limit (by norm_num : (0:ℝ)<α)).eventually_lt (mixture_limit (by norm_num : (0:ℝ)<2*α)) line_reversal)).exists
  obtain ⟨g,range,law⟩ := mix_density hk
  refine ⟨_,inferInstance,(k:ℝ)⁻¹,by positivity,g,range,?_,law,(α,α),?_,?_⟩
  · intro z; have h := range (ellipseSquare (k:ℝ)⁻¹ z) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact ⟨h.1,h.2.comp (by unfold ellipseSquare; exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z |>.pow 2).add (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z).div_const.pow 2))⟩
  · intro eq; have := congrArg Prod.fst eq; norm_num at this
  · simpa [two_smul,two_mul] using depth
end DiameterDiskDepth
end
