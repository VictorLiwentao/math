module

public import SolvedProblems.InformationGammaCrossing

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real InformationFluctuations Set

def centered (μ : Measure ℝ) := shift μ (-(∫x,x ∂μ))
def Marginals (jointLaw : Measure (ℝ×ℝ)) (μ ν : Measure ℝ) := jointLaw.map Prod.fst=μ ∧ jointLaw.map Prod.snd=ν
def cost (z : ℝ×ℝ) := (z.2-z.1)^2

/-- Quadratic Wasserstein distance on laws with finite second moments. The
infimum ranges over all finite-cost couplings with the specified marginals. -/
def wassersteinTwo (μ ν : Measure ℝ) : ℝ :=
  sInf {r : ℝ | ∃jointLaw : Measure (ℝ×ℝ),Marginals jointLaw μ ν ∧ Integrable cost jointLaw ∧ r=sqrt (∫z,cost z ∂jointLaw)}

theorem wasserstein_le {μ ν jointLaw} (m : Marginals jointLaw μ ν) (int : Integrable cost jointLaw) :
    wassersteinTwo μ ν≤sqrt (∫z,cost z ∂jointLaw) := by
  unfold wassersteinTwo
  apply csInf_le
  · exact ⟨0,by rintro r ⟨_,_,_,rfl⟩;exact sqrt_nonneg _⟩
  · exact ⟨jointLaw,m,int,rfl⟩

theorem shift_shift (μ : Measure ℝ) (a b : ℝ) : shift (shift μ a) b=shift μ (a+b) := by
  unfold shift;rw [Measure.map_map (by fun_prop) (by fun_prop)];congr 1;funext x;dsimp;ring

theorem cost_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) : Integrable cost (joint μ ν) := by
  have M:=joint_marginals μ ν
  have m : MemLp Prod.fst 2 (joint μ ν) := by
    apply (memLp_map_measure_iff (g:=@id ℝ) measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [M.1]
  have n : MemLp Prod.snd 2 (joint μ ν) := by
    apply (memLp_map_measure_iff (g:=@id ℝ) measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rwa [M.2]
  exact (memLp_two_iff_integrable_sq (n.sub m).aestronglyMeasurable).mp (n.sub m)

theorem center_coupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) (mean : (∫x,x ∂μ)=∫x,x ∂ν) (ord : OrderedCrossing μ ν) :
    ∃jointLaw : Measure (ℝ×ℝ),Marginals jointLaw (centered μ) (centered ν) ∧ Integrable cost jointLaw ∧
      (∫z,cost z ∂jointLaw)≤variance id ν-variance id μ := by
  let a:=∫x,x ∂μ
  let F (z : ℝ×ℝ):=(z.1+(-a),z.2+(-a))
  let jointLaw:=joint μ ν
  have mf : Measurable F := (measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const)
  have marg:=joint_marginals μ ν
  have m (t : (ℝ×ℝ)→ℝ) (mt : Measurable t) (which : ∀z,t (F z)=t z+(-a)) :
      (jointLaw.map F).map t=shift (jointLaw.map t) (-a) := by
    rw [shift,Measure.map_map mt mf,Measure.map_map (g:=fun x : ℝ=>x+(-a)) (measurable_id.add measurable_const) mt]
    congr 1;funext z;exact which z
  have unchanged : cost ∘ F=cost := by funext z;unfold cost F;dsimp;ring
  have mc : Measurable cost := by unfold cost;fun_prop
  refine ⟨jointLaw.map F,⟨?_,?_⟩,?_,?_⟩
  · rw [m _ measurable_fst (fun _=>rfl),show jointLaw.map Prod.fst=μ from marg.1];rfl
  · rw [m _ measurable_snd (fun _=>rfl),show jointLaw.map Prod.snd=ν from marg.2];unfold centered;rw [←mean]
  · apply (integrable_map_measure mc.aestronglyMeasurable mf.aemeasurable).mpr
    rw [unchanged];exact cost_integrable hm hn
  · rw [integral_map mf.aemeasurable mc.aestronglyMeasurable]
    change (∫z,(cost ∘ F) z ∂jointLaw)≤_
    rw [unchanged,variance_eq_sub hn,variance_eq_sub hm]
    have h:=cost_bound μ ν hm hn mean ord
    change (∫z,cost z ∂jointLaw)≤(∫y,y^2 ∂ν)-(∫y,y ∂ν)^2-((∫x,x^2 ∂μ)-(∫x,x ∂μ)^2)
    rw [mean];exact h.trans_eq (by ring)

/-- The centered, exponentially smoothed information is within the square
root of the variance deficit of the centered gamma law in quadratic Wasserstein distance. -/
theorem information_wasserstein {n : ℕ} (s : InformationSource n) :
    wassersteinTwo (centered (layer s)) (centered (gammaMeasure (dim n+1) 1)) ≤
      sqrt (dim n-variance (information s.density) (densityMeasure s.density)) ∧
    ∃jointLaw : Measure (ℝ×ℝ),Marginals jointLaw (centered (layer s)) (centered (gammaMeasure (dim n+1) 1)) ∧
      Integrable cost jointLaw ∧ (∫z,cost z ∂jointLaw)≤dim n-variance (information s.density) (densityMeasure s.density) := by
  let d:=n+1
  let μ:=layer s;let γ:=erlang d
  let b:=(∫x,x ∂μ)-((d:ℝ)+1)
  have stat:=erlang_stats d
  have st:=shift_stats stat.1 b
  have mean : (∫x,x ∂μ)=∫x,x ∂shift γ b := by rw [st.2.1,stat.2.1];dsimp [b];ring
  obtain ⟨jointLaw,M,I,B⟩:=center_coupling (layerLp s) st.1 mean (layer_crossing s b)
  have same : centered (shift γ b)=centered γ := by
    rw [centered,centered,st.2.1,shift_shift];congr 1;ring
  rw [same] at M
  rw [st.2.2,stat.2.2,layer_variance] at B
  have defdim : (d:ℝ)=dim n := by simp [d,dim]
  have law : γ=gammaMeasure (dim n+1) 1 := by change gammaMeasure ((d:ℝ)+1) 1=_;rw [defdim]
  rw [defdim] at B
  have B' : (∫z,cost z ∂jointLaw)≤dim n-variance (information s.density) (densityMeasure s.density) := by linarith
  rw [law] at M
  exact ⟨(wasserstein_le M I).trans (Real.sqrt_le_sqrt B'),jointLaw,M,I,B'⟩

end InformationTransport
