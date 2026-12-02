module

public import SolvedProblems.ProcessInformationNoiseCoordinates
public import SolvedProblems.ProcessInformationVariance

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def summaryEnergy (m j l:ℕ) : (ℝ×(Fin l→ℝ))→ℝ :=
  (fun p=>energy m j p.1)+(fun p=>noiseSum m p.2)

set_option maxHeartbeats 40000 in
theorem summary_lp {m j l:ℕ} (hm:0<m) (hj:j≤m) :
    MemLp (summaryEnergy m j l) 2 (latent.prod (noises m l)) := by
  unfold summaryEnergy
  apply MemLp.add
  · exact (energy_lp hm hj).comp_fst (noises m l)
  · exact (noise_sum_lp m l).comp_snd latent

set_option maxHeartbeats 40000 in
theorem row_lp {m j l:ℕ} (hm:0<m) (hj:j≤m) : MemLp (rowEnergy m j l) 2 (rowLaw m j l) := by
  have e : rowEnergy m j l=summaryEnergy m j l ∘ summary (j:=j) (l:=l) := rfl
  rw [e]
  exact (summary_lp hm hj).comp_measurePreserving (summary_pres m j l)

theorem row_var {m j l:ℕ} (hm:0<m) (hj:j≤m) (hl:l≤m) :
    variance (rowEnergy m j l) (rowLaw m j l)=variance (energy m j) latent+count m l := by
  have hf : Measurable (fun a:ℝ×(Fin l→ℝ) => energy m j a.1+noiseSum m a.2) :=
    ((energy_meas ..).comp measurable_fst).add ((noise_sum_meas ..).comp measurable_snd)
  exact ((summary_pres m j l).variance_fun_comp hf.aemeasurable).trans
    ((variance_add_prod (energy_lp hm hj) (noise_sum_lp m l)).trans (by rw [noise_sum_var hl]))

theorem row_mean {m j l:ℕ} (hm:0<m) (hj:j≤m) (hl:l≤m) :
    (∫p,rowEnergy m j l p ∂rowLaw m j l)=(∫z,energy m j z ∂latent)+count m l := by
  have hf : Measurable (fun a:ℝ×(Fin l→ℝ) => energy m j a.1+noiseSum m a.2) :=
    ((energy_meas ..).comp measurable_fst).add ((noise_sum_meas ..).comp measurable_snd)
  rw [show (∫p,rowEnergy m j l p ∂rowLaw m j l)=_ from push_integral (summary_pres m j l) hf]
  rw [integral_add (((energy_lp hm hj).integrable (by norm_num)).comp_fst _) (((noise_sum_lp m l).integrable (by norm_num)).comp_snd _),
    integral_fun_fst (energy m j),integral_fun_snd (@noiseSum m l),noise_sum_mean hl];simp

theorem row_var_error {m j l:ℕ} (hm:0<m) (hj:j≤m) (hl:l≤j) (close:j≤l+1) :
    |variance (rowEnergy m j l) (rowLaw m j l)-(1+(j:ℝ)+l)/4|≤4*slope m j+5 := by
  rw [row_var hm hj (hl.trans hj)]
  have A:=variance_approx hm hj
  have Q:=quota_error (hl.trans hj)
  have A' : |(count m l:ℝ)-quota m j|≤2 := by
    have diff : |quota m l-quota m j|≤1 := by
      rcases Nat.eq_or_lt_of_le hl with e|e
      · simp [e]
      · have eq : j=l+1 := by omega
        have H := quota_step (show l<m by omega)
        rw [eq];exact abs_le.mpr ⟨by linarith [H.2],by linarith [H.1]⟩
    exact (abs_sub_le _ (quota m l) _).trans (by linarith)
  rw [quota] at A'
  have JL : (l:ℝ)≤j := by exact_mod_cast hl
  have LJ : (j:ℝ)≤l+1 := by exact_mod_cast close
  obtain ⟨a,b⟩:=abs_le.mp A
  obtain ⟨c,d⟩:=abs_le.mp A'
  apply abs_le.mpr;constructor <;> nlinarith

end ProcessInformation
