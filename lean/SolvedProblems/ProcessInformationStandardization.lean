module

public import SolvedProblems.ProcessInformationPrior
public import SolvedProblems.ProcessInformationLimit

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

theorem prefix_centered {k j l : ℕ} (hj:j≤blockSize k) :
    ∀ᵐp ∂prefixLaw k j l, information (prefixPdf k j l) p -
      ∫u,information (prefixPdf k j l) u ∂prefixLaw k j l =
      prefixEnergy k j l p-∫u,prefixEnergy k j l u ∂prefixLaw k j l := by
  have mean := integral_congr_ae (prefix_info (k:=k) (j:=j) (l:=l))
  rw [integral_add ((prefix_lp hj).integrable (by norm_num)) (integrable_const _),integral_const] at mean
  simp only [probReal_univ,one_smul] at mean
  filter_upwards [prefix_info (k:=k) (j:=j) (l:=l)] with p hp;rw [hp,mean];ring

theorem actual_end_centered (k:ℕ) :
    ∀ᵐp ∂prefixLaw k (blockSize k) (blockSize k),
      information (prefixPdf k (blockSize k) (blockSize k)) p -
      ∫u,information (prefixPdf k (blockSize k) (blockSize k)) u ∂prefixLaw k (blockSize k) (blockSize k)=centeredEnd k p := by
  let m:=blockSize k
  have A:Integrable (pastEnergy k) (pastLaw k):=(past_lp k).integrable (by norm_num)
  have B:Integrable (rowEnergy m m m) (rowLaw m m m):=(row_lp (size_pos k) le_rfl).integrable (by norm_num)
  filter_upwards [prefix_centered (k:=k) (l:=m) le_rfl] with p hp;rw [hp]
  change pastEnergy k p.1+rowEnergy m m m p.2-(∫u,pastEnergy k u.1+rowEnergy m m m u.2 ∂(pastLaw k).prod (rowLaw m m m))=_
  rw [integral_add (A.comp_fst _) (B.comp_snd _),integral_fun_fst (pastEnergy k),integral_fun_snd (rowEnergy m m m)]
  simp [centeredEnd,centeredPast,centeredLast,m];ring

def actualEndLaw (k:ℕ) :=
  lawOf (prefixLaw k (blockSize k) (blockSize k)) (standardized (prefixPdf k (blockSize k) (blockSize k)))

theorem process_endpoint_clt : Tendsto actualEndLaw atTop (𝓝 limitLaw) := by
  let m:=blockSize
  let a (k:ℕ):= (sqrt (2*(endVar k/m k)))⁻¹
  have rt:Tendsto (fun k=>sqrt (2*(endVar k/m k))) atTop (𝓝 (sqrt (2*(1/2)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (endpoint_variance_ratio.const_mul 2)
  have ac:Tendsto a atTop (𝓝 1) := by simpa [a] using rt.inv₀ (by norm_num)
  have H:=weak_scale ac end_CLT
  have ident : limitLaw.map ((1:ℝ)*·)=limitLaw := by apply Subtype.ext;simpa using (Measure.map_id (μ:=(limitLaw:Measure ℝ)))
  rw [ident] at H
  apply H.congr'
  filter_upwards [endpoint_variance_ratio.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1/2))] with k pos
  let Q:=prefixLaw k (m k) (m k)
  let Φ:=prefixPdf k (m k) (m k)
  have mp:0<(m k:ℝ):=by exact_mod_cast size_pos k
  have vp:0<endVar k:=(div_pos_iff_of_pos_right mp).mp pos
  have factor : a k*stretch (m k)=(sqrt (endVar k))⁻¹ := by
    dsimp [a,stretch];rw [Real.sqrt_mul (by norm_num),Real.sqrt_div vp.le]
    field_simp [ne_of_gt (sqrt_pos.mpr mp),ne_of_gt (sqrt_pos.mpr vp)]
  apply Subtype.ext
  change (Q.map (fun p=>stretch (m k)*centeredEnd k p)).map (a k*·)=Q.map (standardized Φ)
  have ms : Measurable (fun p=>stretch (m k)*centeredEnd k p) := measurable_const.mul (centeredEnd_meas k)
  rw [Measure.map_map (measurable_const_mul _) ms]
  apply Measure.map_congr
  have dens : densityMeasure Φ=Q := (prefix_density ..).symm
  filter_upwards [actual_end_centered k] with p hp
  change a k*(stretch (m k)*centeredEnd k p)=(information Φ p-∫u,information Φ u ∂densityMeasure Φ)/sqrt (variance (information Φ) (densityMeasure Φ))
  rw [dens,hp,←mul_assoc,factor,inv_mul_eq_div]
  rfl

end ProcessInformation
