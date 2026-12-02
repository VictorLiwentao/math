module

public import SolvedProblems.ProcessInformationRowVariance
public import SolvedProblems.ProcessInformationPathLaw

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def pastEnergy (k:ℕ) (p:Past k) := ∑i:Fin k,rowEnergy (blockSize i) (blockSize i) (blockSize i) (p i)
def prefixEnergy (k j l : ℕ) (p:Prefix k j l) := pastEnergy k p.1+rowEnergy (blockSize k) j l p.2

theorem past_lp (k:ℕ) : MemLp (pastEnergy k) 2 (pastLaw k) := by
  apply memLp_finsetSum (f:=fun (i:Fin k) (p:Past k)=>rowEnergy (blockSize i) (blockSize i) (blockSize i) (p i));intro i _
  exact (row_lp (size_pos i) le_rfl).comp_measurePreserving (measurePreserving_eval _ i)
theorem prefix_lp {k j l:ℕ} (hj:j≤blockSize k) : MemLp (prefixEnergy k j l) 2 (prefixLaw k j l) :=
  ((past_lp k).comp_fst _).add ((row_lp (size_pos k) hj).comp_snd _)

theorem past_info (k:ℕ) : ∀ᵐ p ∂pastLaw k,information (pastPdf k) p=pastEnergy k p+k*log (massOf latentWeight) := by
  let m (i:Fin k):=blockSize i
  letI (i:Fin k) : IsProbabilityMeasure (densityMeasure (rowPdf (m i) (m i) (m i))) :=
    row_density .. ▸ (inferInstance : IsProbabilityMeasure (rowLaw (m i) (m i) (m i)))
  have pi := info_pi_ae (fun (i:Fin k)=>rowPdf (m i) (m i) (m i)) (fun _=>row_meas ..) (fun i=>row_nn _ _ _)
  simp_rw [←row_density] at pi
  have ae (i:Fin k) := (measurePreserving_eval (fun i:Fin k=>rowLaw (m i) (m i) (m i)) i).quasiMeasurePreserving.ae (row_info_ae (size_pos i))
  filter_upwards [pi,ae_all_iff.mpr ae] with p hp he
  change information (fun p:Past k=>∏i,rowPdf (m i) (m i) (m i) (p i)) p=_
  rw [hp];simp_rw [he];simp [pastEnergy,m,Finset.sum_add_distrib]

theorem prefix_info {k j l:ℕ} : ∀ᵐ p ∂prefixLaw k j l,information (prefixPdf k j l) p=
    prefixEnergy k j l p+(k+1)*log (massOf latentWeight) := by
  have S : ∀ᵐp ∂prefixLaw k j l,0<prefixPdf k j l p := by
    rw [prefix_density];exact (ae_withDensity_iff (prefix_meas ..).ennreal_ofReal).mpr (ae_of_all _ (fun p h=>ENNReal.ofReal_ne_zero_iff.mp h))
  have first := (measurePreserving_fst (μ:=pastLaw k) (ν:=rowLaw (blockSize k) j l)).quasiMeasurePreserving.ae (past_info k)
  have last := (measurePreserving_snd (μ:=pastLaw k) (ν:=rowLaw (blockSize k) j l)).quasiMeasurePreserving.ae (row_info_ae (j:=j) (l:=l) (size_pos k))
  filter_upwards [S,first,last] with p hp h₁ h₂
  have H := (pos_mul (past_nn k p.1) (row_nn ..)).mp hp
  have id : information (prefixPdf k j l) p = information (pastPdf k) p.1+information (rowPdf (blockSize k) j l) p.2 := by
    simp [information,prefixPdf,Real.log_mul H.1.ne' H.2.ne',add_comm]
  rw [id,h₁,h₂];unfold prefixEnergy;ring

end ProcessInformation
