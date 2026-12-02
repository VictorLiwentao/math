module

public import SolvedProblems.ProcessInformationRowShape
public import SolvedProblems.ProcessInformationVariance

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def noises (m l : ℕ) := Measure.pi fun i : Fin l=>noiseLaw m i
instance (m l : ℕ) : IsProbabilityMeasure (noises m l) := by unfold noises;infer_instance
def summary {j l : ℕ} (p:Row j l) := (p.1.1,p.2)
theorem summary_pres (m j l : ℕ) : MeasurePreserving (summary (j:=j) (l:=l)) (rowLaw m j l) (latent.prod (noises m l)) := by
  have ms : Measurable (summary (j:=j) (l:=l)) := by unfold summary;fun_prop
  have mp := (measurePreserving_fst (μ:=latent) (ν:=Measure.infinitePi (fun _ : ℕ=>unitLaw))).prod (fin_coords (noiseLaw m) l)
  exact ⟨ms,by rw [rowLaw,Measure.map_map ms (draw_meas ..)];exact mp.map_eq⟩

theorem noise_energy_meas (m i : ℕ) : Measurable (noiseEnergy m i) := by unfold noiseEnergy;by_cases h:active m i <;> simp [h] <;> fun_prop
theorem noise_sum_meas (m l : ℕ) : Measurable (@noiseSum m l) := by unfold noiseSum;exact Finset.measurable_sum _ fun i _=>(noise_energy_meas m i).comp (measurable_pi_apply i)
theorem row_energy_meas (m j l : ℕ) : Measurable (rowEnergy m j l) :=
  ((energy_meas ..).comp (measurable_fst.comp measurable_fst)).add ((noise_sum_meas ..).comp measurable_snd)
theorem noise_energy_lp (m i : ℕ) : MemLp (noiseEnergy m i) 2 (noiseLaw m i) := by
  by_cases h : active m i
  · rw [show noiseEnergy m i=id by funext x;simp [noiseEnergy,h]];simpa [noiseLaw,h] using exp_stats.1
  · rw [show noiseEnergy m i=(fun _=>0) by funext x;simp [noiseEnergy,h]];exact memLp_const 0
theorem noise_var (m i : ℕ) : variance (noiseEnergy m i) (noiseLaw m i)=if active m i then 1 else 0 := by
  by_cases h:active m i
  · rw [show noiseEnergy m i=id by funext x;simp [noiseEnergy,h]];simpa [noiseLaw,h] using exp_stats.2.2
  · rw [show noiseEnergy m i=(0:ℝ→ℝ) by funext x;simp [noiseEnergy,h]];simp [h]
theorem noise_mean (m i : ℕ) : (∫z,noiseEnergy m i z ∂noiseLaw m i)=if active m i then 1 else 0 := by
  by_cases h:active m i
  · simpa [noiseEnergy,noiseLaw,h] using exp_stats.2.1
  · simp [noiseEnergy,noiseLaw,h]

theorem noise_sum_lp (m l : ℕ) : MemLp (@noiseSum m l) 2 (noises m l) := by
  apply memLp_finsetSum (f:=fun (i:Fin l) (w:Fin l→ℝ)=>noiseEnergy m i (w i));intro i _; exact (noise_energy_lp m i).comp_measurePreserving (measurePreserving_eval _ i)

theorem count_fin {m l:ℕ} (hl:l≤m) : (∑i:Fin l,if active m i then (1:ℝ) else 0)=count m l := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>if active m i then (1:ℝ) else 0)]
  exact_mod_cast count_eq_sum hl

theorem noise_sum_var {m l:ℕ} (hl:l≤m) : variance (@noiseSum m l) (noises m l)=count m l := by
  have H := variance_sum_pi (fun (i:Fin l)=>noise_energy_lp m i)
  simp_rw [noise_var] at H
  rw [← count_fin hl]
  convert H using 2 <;> first | rfl | (funext p;simp [noiseSum,Finset.sum_apply])
theorem push_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ:Measure A} {ν:Measure B} {p:A→B} (h:MeasurePreserving p μ ν) {f:B→ℝ} (m:Measurable f) :
    (∫x,f (p x) ∂μ)=∫y,f y ∂ν := by rw [←integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq]
theorem noise_sum_mean {m l : ℕ} (hl:l≤m) : (∫ w,noiseSum m w ∂noises m l)=count m l := by
  unfold noiseSum;rw [integral_finsetSum,←count_fin hl]
  · apply Finset.sum_congr rfl;intro i _
    exact (push_integral (measurePreserving_eval _ i) (noise_energy_meas ..)).trans (noise_mean ..)
  · intro i _;exact ((noise_energy_lp m i).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)


end ProcessInformation
