module

public import SolvedProblems.InformationGammaCrossing
public import SolvedProblems.InformationProfileLimit
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal
def standardGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
def modeLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨erlang (n+1),inferInstance⟩ : ProbabilityMeasure ℝ) (fun y=>shortStep n*(y-dim n))

def modeFactor (n : ℕ) := rootDim n*exp (-(dim n))*(dim n)^(n+1)/((n+1).factorial:ℝ)
theorem modeFactor_stirling (n : ℕ) : modeFactor n=(sqrt 2*Stirling.stirlingSeq (n+1))⁻¹ := by
  let d:=n+1
  have pos : (0:ℝ)<d:=by dsimp [d];positivity
  have rt : sqrt (2:ℝ)≠0:=by positivity
  have fact : (d.factorial:ℝ)≠0:=by positivity
  have e : exp (d:ℝ)=(exp 1)^d := by simpa using Real.exp_nat_mul 1 d
  have dim_eq : dim n=(d:ℝ) := by simp [dim,d]
  have r : rootDim n=sqrt (d:ℝ) := by simp [rootDim,d]
  change rootDim n*exp (-(dim n))*(dim n)^d/(d.factorial:ℝ)=(sqrt 2*Stirling.stirlingSeq d)⁻¹
  rw [dim_eq,r,Stirling.stirlingSeq,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.exp_neg,e,div_pow]
  field_simp

theorem modeFactor_limit : Tendsto modeFactor atTop (𝓝 ((sqrt (2*Real.pi))⁻¹)) := by
  have h:=Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have e: sqrt (2*Real.pi)=sqrt 2*sqrt Real.pi:=Real.sqrt_mul (by norm_num) _
  change Tendsto (fun n=>modeFactor n) _ _
  simpa [modeFactor_stirling,e,Function.comp_def] using (tendsto_const_nhds.mul h).inv₀ (show sqrt 2*sqrt Real.pi≠0 by positivity)

def modeDensity (n : ℕ) (x : ℝ) := rootDim n*erlangDensity (n+1) (dim n+rootDim n*x)
theorem mode_density (n : ℕ) : (modeLaw n : Measure ℝ)=densityMeasure (modeDensity n) := by
  change (erlang (n+1)).map (fun y : ℝ=>(rootDim n)⁻¹*(y-dim n))=_
  rw [erlang_density,densityMeasure,affine_density_image (dim n) (rootDim_pos n) (erlangDensity_meas _).real_toNNReal.coe_nnreal_ennreal]
  congr 1;funext z;change ENNReal.ofReal _*ENNReal.ofReal _=ENNReal.ofReal _
  rw [←ENNReal.ofReal_mul (rootDim_pos n).le];rfl

theorem mode_formula (n : ℕ) (x : ℝ) : modeDensity n x=modeFactor n*profileWeight n (fun _=>0) x := by
  let r:=rootDim n;let d:=dim n
  have pr : 0<r:=rootDim_pos n
  have pd : 0<d:=by dsimp [d,dim];positivity
  have sq : r^2=d:=rootDim_sq n
  have width : d+r*x=d*(1+r⁻¹*x) := by rw [←sq];field_simp <;> ring
  have dens:=erlang_shift_formula (n+1) (Nat.succ_ne_zero _) 0 (d+r*x)
  simp only [sub_zero,Real.exp_zero,one_div] at dens
  change r*erlangDensity (n+1) (d+r*x)=_
  rw [dens,neg_add,Real.exp_add,show max (d+r*x) 0=d*max (1+r⁻¹*x) 0 by rw [width, mul_max_of_nonneg _ _ pd.le,mul_zero],mul_pow]
  simp only [modeFactor,profileWeight,profileWidth,shortStep,mul_zero,add_zero,←one_div]
  dsimp [r,d];ring

theorem mode_clt : Tendsto modeLaw atTop (𝓝 standardGaussian) := by
  have pdf (z : ℝ) : Tendsto (fun n=>modeDensity n z) atTop (𝓝 (gaussianPDFReal 0 1 z)) := by
    simpa [mode_formula,gaussianPDFReal,neg_div] using modeFactor_limit.mul (profile_weight_limit (fun _=>0) z)
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G op
  have mle (n : ℕ) : Measurable (modeDensity n) := measurable_const.mul ((erlangDensity_meas _).comp (measurable_const.add (measurable_const.mul measurable_id)))
  change gaussianReal 0 1 G≤_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ op.measurableSet]
  have series (n) : (modeLaw n : Measure ℝ) G=∫⁻z in G,ENNReal.ofReal (modeDensity n z) := by
    rw [mode_density,densityMeasure,withDensity_apply _ op.measurableSet];rfl
  simp_rw [series]
  calc
    _=∫⁻z in G,liminf (fun n=>ENNReal.ofReal (modeDensity n z)) atTop := by
      apply lintegral_congr;intro z;exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (pdf z)).liminf_eq).symm
    _≤_ := lintegral_liminf_le (fun n=>(mle n).ennreal_ofReal)

end InformationTransport
