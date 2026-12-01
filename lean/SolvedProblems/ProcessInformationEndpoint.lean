module

public import SolvedProblems.ProcessInformationSignal
public import SolvedProblems.ProcessInformationRowVariance

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

def rowScaled (m:ℕ) := lawOf (rowLaw m m m) (fun p=>stretch m*(rowEnergy m m m p-∫t,rowEnergy m m m t ∂rowLaw m m m))

theorem row_clt : Tendsto rowScaled atTop (𝓝 limitLaw) := by
  have h:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (signal_clt.prodMk_nhds noise_clt)
  have g:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_fst.add continuous_snd)
  change Tendsto (fun m=>((signalLaw m).prod (lawOf (noises m m) (noise m))).map (fun z:ℝ×ℝ=>z.1+z.2)) atTop (𝓝 limitLaw) at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply Subtype.ext
  change ((latent.map (signal m)).prod ((noises m m).map (noise m))).map _=(rowLaw m m m).map _
  have sn:Measurable (signal m) := measurable_const.mul ((energy_meas ..).sub_const _)
  have ns:Measurable (noise m) := measurable_const.mul ((noise_sum_meas ..).sub_const _)
  have ma : Measurable (fun p:ℝ×ℝ=>p.1+p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_prod_map _ _ sn ns,Measure.map_map ma (sn.prodMap ns),
      ←(summary_pres m m m).map_eq,Measure.map_map (ma.comp (sn.prodMap ns)) (summary_pres m m m).measurable]
  rw [row_mean hm le_rfl le_rfl]
  congr 1;funext p;dsimp [rowEnergy,signal,noise,summary,Function.comp_def];ring

end ProcessInformation
