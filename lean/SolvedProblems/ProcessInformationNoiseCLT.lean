module

public import SolvedProblems.ProcessInformationNoiseCoordinates
public import SolvedProblems.ProcessInformationConvolution
public import SolvedProblems.InformationEndpointNormality
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

def lawOf {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (x:A→ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure A) x

theorem weak_scale {a : ℕ→ℝ} {b : ℝ} {μ:ℕ→ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (ha : Tendsto a atTop (𝓝 b)) (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun k=>(μ k).map (a k*·)) atTop (𝓝 (ν.map (b*·))) := by
  have scale (x : ℝ) (P : ProbabilityMeasure ℝ) :
      ((diracProba x).prod P).map (fun z : ℝ×ℝ=>z.1*z.2)=P.map (x*·) := by
    apply Subtype.ext
    change ((Measure.dirac x).prod (P:Measure ℝ)).map _=_
    rw [Measure.dirac_prod,Measure.map_map (by fun_prop) (by fun_prop)];rfl
  have h:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ha).prodMk_nhds hμ)
  have g:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_fst.mul continuous_snd)
  change Tendsto (fun k=>((diracProba (a k)).prod (μ k)).map (fun z : ℝ×ℝ=>z.1*z.2)) atTop
    (𝓝 (((diracProba b).prod ν).map (fun z : ℝ×ℝ=>z.1*z.2))) at g
  simpa only [scale] using g

theorem char_sum {ι:Type*} [Fintype ι] (μ:ι→Measure ℝ) [∀i,IsProbabilityMeasure (μ i)]
    (f:ι→ℝ→ℝ) (mf:∀i,Measurable (f i)) (t:ℝ) :
    charFun ((Measure.pi μ).map (fun w=>∑i,f i (w i))) t=∏i,charFun ((μ i).map (f i)) t := by
  classical
  have ms : Measurable (fun w:ι→ℝ=>∑i,f i (w i)) :=
    Finset.measurable_sum _ (fun i _=>(mf i).comp (measurable_pi_apply i))
  let e (y:ℝ) := Complex.exp ((t:ℂ)*(y:ℂ)*Complex.I)
  have me : Measurable e := by unfold e;fun_prop
  simp only [charFun_apply_real]
  change (∫x,e x ∂(Measure.pi μ).map (fun w=>∑i,f i (w i)))=∏i,∫x,e x ∂(μ i).map (f i)
  rw [integral_map ms.aemeasurable me.aestronglyMeasurable]
  simp_rw [integral_map (mf _).aemeasurable me.aestronglyMeasurable]
  simp only [e,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i x=>Complex.exp ((t:ℂ)*(f i x:ℂ)*Complex.I))

def signalFrac := latentVariance/256
def noiseFrac := 1/2-signalFrac
theorem noiseFrac_pos : 0<noiseFrac := by unfold noiseFrac signalFrac;linarith [latentVariance_le]

theorem quota_end {m:ℕ} (hm:0<m) : quota m m=m*noiseFrac := by
  unfold quota slope noiseFrac signalFrac
  have A := amp_sq hm
  nlinarith [congrArg (fun t:ℝ=>latentVariance*m*t) A]

theorem count_ratio : Tendsto (fun m:ℕ=>(count m m:ℝ)/m) atTop (𝓝 noiseFrac) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun m:ℕ => noiseFrac-1/m) (h:=fun m:ℕ=>noiseFrac+1/m)
  · simpa using (tendsto_const_nhds (x:=noiseFrac)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  · simpa using (tendsto_const_nhds (x:=noiseFrac)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  all_goals filter_upwards [eventually_gt_atTop 0] with m hm
  all_goals have H:=abs_le.mp (quota_error (m:=m) le_rfl);rw [quota_end hm] at H
  all_goals have M : 0<(m:ℝ) := by exact_mod_cast hm
  · rw [le_div_iff₀ M];rw [sub_mul,div_mul_cancel₀ _ M.ne'];nlinarith [H.1]
  · rw [div_le_iff₀ M];rw [add_mul,div_mul_cancel₀ _ M.ne'];nlinarith [H.2]

theorem count_grows : Tendsto (fun m=>count m m) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  have Q : Tendsto (fun m:ℕ=>(count m m:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (half_pos noiseFrac_pos))
    filter_upwards [count_ratio.eventually (eventually_gt_nhds (half_lt_self noiseFrac_pos)),eventually_gt_atTop 0] with m hm pos
    have P : 0<(m:ℝ) := by exact_mod_cast pos
    simpa only [Function.comp_apply,mul_comm] using ((lt_div_iff₀ P).mp hm).le
  exact tendsto_atTop.mpr fun k=> (Q.eventually_ge_atTop (k:ℝ)).mono fun m h=>by exact_mod_cast h

def residue (m i : ℕ) (w : ℝ) := if active m i then w-1 else 0
theorem residue_meas (m i:ℕ) : Measurable (residue m i) := by unfold residue;by_cases h:active m i <;> simp [h] <;> fun_prop
def noiseStd (m:ℕ) := lawOf (noises m m) (fun w=>(sqrt (count m m))⁻¹*∑i:Fin m,residue m i (w i))
def centeredExp := expLaw.map (fun x : ℝ=>x-1)
def gaussianUnit : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

theorem noise_std_char (m:ℕ) (t:ℝ) :
    charFun (noiseStd m : Measure ℝ) t = (charFun centeredExp ((sqrt (count m m))⁻¹*t))^(count m m) := by
  classical
  let s := (sqrt (count m m))⁻¹*t
  change charFun ((noises m m).map _) t=_
  have ms : Measurable (fun w:Fin m→ℝ=>∑i:Fin m,residue m i (w i)) :=
    Finset.measurable_sum _ fun i _=>(residue_meas m i).comp (measurable_pi_apply i)
  rw [charFun_map_mul_comp ms.aemeasurable,
    noises,char_sum (fun (i:Fin m)=>noiseLaw m i) (fun i=>residue m i) (fun i=>residue_meas m i)]
  have single (i:Fin m) : charFun ((noiseLaw m i).map (residue m i)) s=(charFun centeredExp s)^(if active m i then 1 else 0 : ℕ) := by
    by_cases h:active m i
    · rw [show residue m i=(fun x:ℝ=>x-1) by funext;simp [residue,h]];simp [noiseLaw,h,centeredExp]
    · rw [show residue m i=(fun _:ℝ=>0) by funext;simp [residue,h]];simp [noiseLaw,h,charFun_dirac]
  change (∏i:Fin m,charFun ((noiseLaw m i).map (residue m i)) s)=_
  simp_rw [single,Finset.prod_pow_eq_pow_sum]
  congr 1;rw [Fin.sum_univ_eq_sum_range (fun i=>if active m i then (1:ℕ) else 0)];exact count_eq_sum le_rfl

theorem noise_std_CLT : Tendsto noiseStd atTop (𝓝 gaussianUnit) := by
  have M : (∫x,x-1 ∂expLaw)=0 := by rw [integral_sub (f:=fun x:ℝ=>x) (g:=fun _:ℝ=>1) (exp_stats.1.integrable (by norm_num)) (integrable_const _)];rw [exp_stats.2.1];simp
  have V := variance_sub_const (μ:=expLaw) measurable_id.aestronglyMeasurable 1
  have lp : MemLp (fun x : ℝ=>x-1) 2 expLaw := exp_stats.1.sub (memLp_const _)
  have vv : variance (fun x:ℝ=>x-1) expLaw=1 := V.trans exp_stats.2.2
  rw [variance_eq_sub lp] at vv
  change (∫x,(x-1)^2 ∂expLaw)-(∫x,x-1 ∂expLaw)^2=1 at vv
  simp only [M,zero_pow (by decide : 2≠0),sub_zero] at vv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr;intro t
  simp_rw [noise_std_char]
  have h:=tendsto_charFun_inv_sqrt_mul_pow (P:=expLaw) (X:=fun x:ℝ=>x-1) (by fun_prop) M vv t
  simpa [gaussianUnit,centeredExp,charFun_gaussianReal,neg_div,Function.comp_def] using h.comp count_grows

end ProcessInformation
