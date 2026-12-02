module

public import SolvedProblems.InformationAffineProfile
public import SolvedProblems.ProcessInformationLatent
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

private theorem lint_density {α : Type*} [MeasureSpace α] {p : α→ℝ} (mp : Measurable p)
    {f : α→ℝ≥0∞} (mf : Measurable f) :
    (∫⁻x,f x ∂densityMeasure p)=∫⁻x,ENNReal.ofReal (p x)*f x := by
  exact lintegral_withDensity_eq_lintegral_mul _ mp.ennreal_ofReal mf

/-- The density after an independent draw is transformed using the already observed prefix. -/
theorem extend_density {α β γ : Type*} [MeasureSpace α] [MeasureSpace γ] [SFinite (volume:Measure γ)] [SFinite (volume:Measure α)]
    [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] {p : α→ℝ}
    (mp : Measurable p) (nn : ∀x,0≤p x) [IsProbabilityMeasure (densityMeasure p)]
    {T : α×β→γ} (mt : Measurable T) {q : α×γ→ℝ} (mq : Measurable q)
    (fiber : ∀ x,ν.map (fun u => T (x,u)) = densityMeasure (fun t => q (x,t))) :
    ((densityMeasure p).prod ν).map (fun a => (a.1,T a)) =
      densityMeasure (fun a : α×γ => p a.1*q a) := by
  apply Measure.ext_of_lintegral
  intro f mf
  have mcomp := mf.comp (measurable_fst.prodMk mt)
  rw [lintegral_map mf (measurable_fst.prodMk mt),lintegral_prod (f:=fun x => f (x.1,T x)) mcomp.aemeasurable]
  have fmeas : Measurable (fun x => ∫⁻u,f (x,T (x,u)) ∂ν) := Measurable.lintegral_prod_right (f:=fun x u => f (x,T (x,u))) mcomp
  rw [lint_density mp fmeas,lint_density (p:=fun a : α×γ => p a.1*q a) ((mp.comp measurable_fst).mul mq) mf]
  change _=∫⁻ x,ENNReal.ofReal (p x.1*q x)*f x ∂(volume:Measure α).prod volume
  rw [lintegral_prod _ (by fun_prop)]
  apply lintegral_congr;intro x
  have mt' : Measurable (fun u => T (x,u)) := mt.comp (measurable_const.prodMk measurable_id)
  have mf' : Measurable (fun t : γ => f (x,t)) := mf.comp (measurable_const.prodMk measurable_id)
  have mq' : Measurable (fun t : γ => q (x,t)) := mq.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_map mf' mt',fiber x,lint_density mq' mf',←lintegral_const_mul (f:=fun y=>ENNReal.ofReal (q (x,y))*f (x,y)) _ (mq'.ennreal_ofReal.mul mf')]
  simp_rw [ENNReal.ofReal_mul (nn x),mul_assoc]

def unitPdf : ℝ→ℝ := (Icc (0:ℝ) 1).indicator (fun _=>1)
def unitLaw := densityMeasure unitPdf
theorem unit_meas : Measurable unitPdf := measurable_const.indicator measurableSet_Icc
theorem unit_nn (u : ℝ) : 0≤unitPdf u := indicator_nonneg (fun _ _ => by norm_num) _
theorem unit_restrict : unitLaw=(volume : Measure ℝ).restrict (Icc 0 1) := by
  unfold unitLaw densityMeasure unitPdf
  convert (withDensity_indicator (μ:=volume) (f:=fun _ : ℝ => (1:ℝ≥0∞)) (s:=Icc (0:ℝ) 1) measurableSet_Icc) using 1
  · congr 1;funext u;by_cases h:u∈Icc (0:ℝ) 1 <;> simp [h]
  · simp
instance : IsProbabilityMeasure unitLaw := by
  refine ⟨?_⟩;simp [unit_restrict,Real.volume_Icc]

def safeWidth (m : ℕ) (z : ℝ) := max (1/2) (1+amp m*z)
theorem width_eq {m:ℕ} (hm:0<m) {z:ℝ} (hz:z∈trunc) : safeWidth m z=1+amp m*z := by
  apply max_eq_right;have h := mul_le_mul_of_nonneg_left hz.1 (amp_pos hm).le
  linarith [amp_le hm]
theorem safe_pos (m : ℕ) (z : ℝ) : 0<safeWidth m z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
def uniformPdf (s u : ℝ) := (Icc 0 s).indicator (fun _=>s⁻¹) u
theorem uniform_scale {s : ℝ} (hs : 0<s) :
    unitLaw.map (fun u=>s*u) = densityMeasure (uniformPdf s) := by
  have H := affine_density_image (c:=0) (r:=s⁻¹) (inv_pos.mpr hs) unit_meas.real_toNNReal.coe_nnreal_ennreal
  simpa only [unitLaw,densityMeasure,inv_inv,sub_zero,zero_add] using H.trans (by
    congr 1;funext x
    by_cases hx : x∈Icc 0 s
    · have h : s⁻¹*x∈Icc (0:ℝ) 1 := ⟨mul_nonneg (inv_pos.mpr hs).le hx.1,by
        rw [←div_eq_inv_mul,div_le_one hs];exact hx.2⟩
      simp [uniformPdf,unitPdf,hx,h,ENNReal.ofReal]
    · have h : s⁻¹*x∉Icc (0:ℝ) 1 := by
        intro ht;apply hx
        refine ⟨nonneg_of_mul_nonneg_right ht.1 (inv_pos.mpr hs),?_⟩
        simpa [←div_eq_inv_mul,div_le_one hs] using ht.2
      simp [uniformPdf,unitPdf,h,hx])

def expPdf : ℝ→ℝ := (Ioi (0:ℝ)).indicator (fun z=>exp (-z))
def expLaw := InformationTransport.erlang 0
instance : IsProbabilityMeasure expLaw := inferInstanceAs (IsProbabilityMeasure (InformationTransport.erlang 0))
theorem exp_density : expLaw=densityMeasure expPdf := by
  rw [expLaw,InformationTransport.erlang_density];congr 1;funext x;simp [expPdf,InformationTransport.erlangDensity]
theorem exp_meas : Measurable expPdf := (by fun_prop : Measurable (fun z : ℝ=>exp (-z))).indicator measurableSet_Ioi
theorem exp_stats : MemLp id 2 expLaw ∧ (∫z,z ∂expLaw)=1 ∧ variance id expLaw=1 := by simpa [expLaw] using InformationTransport.erlang_stats 0
theorem exp_support : ∀ᵐz ∂expLaw,0<z := by
  rw [exp_density];apply (ae_withDensity_iff (f:=fun x=>ENNReal.ofReal (expPdf x)) exp_meas.ennreal_ofReal).mpr
  filter_upwards with z h;by_contra hz;simp [expPdf,hz] at h

end ProcessInformation
