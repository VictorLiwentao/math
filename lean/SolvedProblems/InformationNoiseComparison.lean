module

public import SolvedProblems.InformationLipschitzComparison
public import SolvedProblems.InformationGammaLimit

@[expose] public section
noncomputable section
namespace InformationTransport
open scoped NNReal
open MeasureTheory ProbabilityTheory Real InformationFluctuations
theorem layer_mean {n : ℕ} (s : InformationSource n) : (∫x,x ∂layer s)=s.entropy+1 := by
  letI:=s.probability;letI:=exp_prob
  have mi : Measurable (information s.density) := s.measurable.log.neg
  have ms : Measurable (fun z : Space n×ℝ=>information s.density z.1+z.2):=(mi.comp measurable_fst).add measurable_snd
  have expmean : (∫x,x ∂exponentialLaw)=1 := by rw [exponential_erlang,(erlang_stats 0).2.1];norm_num
  rw [layer,integral_map (f:=fun x : ℝ=>x) ms.aemeasurable measurable_id.aestronglyMeasurable]
  rw [integral_add (f:=fun z : Space n×ℝ=>information s.density z.1) (g:=fun z : Space n×ℝ=>z.2) (s.integrable.comp_fst _)
    (exponential_integrable.comp_snd _),integral_fun_fst,integral_fun_snd (fun y : ℝ=>y),expmean];simp [InformationSource.entropy]

def scaledIntegral (f : ℝ→ℝ) (a : ℝ) (μ : Measure ℝ) := ∫x,f (a*x) ∂μ

theorem scaled_centered (f : ℝ→ℝ) (mf : Measurable f) (a : ℝ) (μ : Measure ℝ) :
    scaledIntegral f a (centered μ)=∫x,f (a*(x-(∫y,y ∂μ))) ∂μ := by
  let F:=fun x=>f (a*x)
  have m : Measurable F:=mf.comp (measurable_const.mul measurable_id)
  rw [scaledIntegral,centered,shift,integral_map (f:=F) (by fun_prop) m.aestronglyMeasurable];rfl

theorem information_noise_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    {n : ℕ} (s : InformationSource n) :
    |(∫z,f z ∂(s.law : Measure ℝ))-scaledIntegral f (shortStep n) (centered (layer s))|≤L*shortStep n := by
  letI:=s.probability;letI:=exp_prob
  let P:= (densityMeasure s.density).prod exponentialLaw
  let I:=information s.density
  let X (z : Space n×ℝ):=I z.1-s.entropy
  let Y (z : Space n×ℝ):=I z.1+z.2-(s.entropy+1)
  let a:=shortStep n
  have mi : Measurable I:=s.measurable.log.neg
  have mx : Measurable X:=(mi.comp measurable_fst).sub measurable_const
  have my : Measurable Y:=((mi.comp measurable_fst).add measurable_snd).sub measurable_const
  have d (z) : (Y z-X z)^2=(z.2-1)^2 := by dsimp [X,Y];ring
  have expmean : (∫x,x ∂exponentialLaw)=1 := by rw [exponential_erlang,(erlang_stats 0).2.1];norm_num
  have lp : MemLp id 2 exponentialLaw := exponential_erlang ▸ (erlang_stats 0).1
  have sq : Integrable (fun y : ℝ=>(y-1)^2) exponentialLaw :=
    (memLp_two_iff_integrable_sq (lp.sub (memLp_const 1)).aestronglyMeasurable).mp (lp.sub (memLp_const 1))
  have cost : Integrable (fun z=>(Y z-X z)^2) P := by simp_rw [d];exact sq.comp_snd _
  have val : (∫z,(Y z-X z)^2 ∂P)=1 := by
    simp_rw [d];rw [show P=(densityMeasure s.density).prod exponentialLaw from rfl,integral_fun_snd (fun y : ℝ=>(y-1)^2)]
    have var : variance id exponentialLaw=1 := by rw [exponential_erlang,(erlang_stats 0).2.2];norm_num
    simp only [probReal_univ,one_smul]
    rwa [variance_eq_integral measurable_id.aemeasurable,show (∫x,id x ∂exponentialLaw)=1 from expmean] at var
  have bound:=integral_gap lip cap a (shortStep_pos n).le mx my cost
  rw [val,Real.sqrt_one,mul_one] at bound
  have mF:=lip.continuous.measurable
  have source : (∫z,f z ∂(s.law : Measure ℝ))=∫z,f (a*X z) ∂P := by
    change (∫z,f z ∂(densityMeasure s.density).map s.centered)=_
    have mz : Measurable s.centered := (mi.sub measurable_const).div_const _
    rw [integral_map mz.aemeasurable mF.aestronglyMeasurable]
    rw [show (∫z,f (a*X z) ∂P)=∫x,f (a*(I x-s.entropy)) ∂densityMeasure s.density from by simpa [P,X] using integral_fun_fst (μ:=(densityMeasure s.density)) (ν:=exponentialLaw) (fun x=>f (a*(I x-s.entropy)))]
    congr 1;funext x;congr 1;change (I x-s.entropy)/rootDim n=(rootDim n)⁻¹*(I x-s.entropy);ring
  have smoothed : scaledIntegral f a (centered (layer s))=∫z,f (a*Y z) ∂P := by
    rw [scaled_centered _ mF,layer_mean,layer,integral_map (f:=fun x : ℝ=>f (a*(x-(s.entropy+1)))) (by exact ((mi.comp measurable_fst).add measurable_snd).aemeasurable) (mF.comp (measurable_const.mul (measurable_id.sub measurable_const))).aestronglyMeasurable]
  rw [source,show shortStep n=a from rfl,smoothed];exact bound

theorem gamma_noise_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C) (n : ℕ) :
    |scaledIntegral f (shortStep n) (centered (erlang (n+1)))-(∫z,f z ∂(modeLaw n : Measure ℝ))|≤L*shortStep n := by
  let γ:=erlang (n+1);let d:=dim n
  let X:=fun x : ℝ=>x-(d+1);let Y:=fun x : ℝ=>x-d
  have D (x) : (Y x-X x)^2=1 := by unfold X Y;ring
  have cost : Integrable (fun x=>(Y x-X x)^2) γ := by simp_rw [D];exact integrable_const _
  have B:=integral_gap lip cap _ (shortStep_pos n).le (X:=X) (Y:=Y) (by fun_prop) (by fun_prop) cost
  simp_rw [D] at B;simp only [integral_const,probReal_univ,one_smul,Real.sqrt_one,mul_one] at B
  rw [scaled_centered _ lip.continuous.measurable,(erlang_stats _).2.1]
  change |_-∫z,f z ∂γ.map (fun y=>shortStep n*(y-d))|≤_
  rw [integral_map (by fun_prop) lip.continuous.measurable.aestronglyMeasurable]
  simpa [X,Y,γ,d,dim] using B

end InformationTransport
