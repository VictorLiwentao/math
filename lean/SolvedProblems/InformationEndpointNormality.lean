module

public import SolvedProblems.InformationNoiseComparison
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real InformationFluctuations Filter
open scoped NNReal Topology

attribute [local instance 2000] sourceFinite sourceBorel

def varianceFraction {n : ℕ} (s : InformationSource n) := variance (information s.density) (densityMeasure s.density)/dim n

theorem endpoint_integral_gap {f : ℝ→ℝ} {L : ℝ≥0} (lip : LipschitzWith L f) {C : ℝ} (cap : ∀x y,dist (f x) (f y)≤C)
    {n : ℕ} (s : InformationSource n) :
    |(∫z,f z ∂(s.law : Measure ℝ))-(∫z,f z ∂(modeLaw n : Measure ℝ))| ≤
      L*(2*shortStep n+sqrt (1-varianceFraction s)) := by
  let μ:=centered (layer s)
  let ν:=centered (erlang (n+1))
  have e : erlang (n+1)=gammaMeasure (dim n+1) 1 := by simp [erlang,dim]
  let a:=shortStep n
  obtain ⟨J,M,I,B⟩:=(information_wasserstein s).2
  rw [←e] at M
  haveI : IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure (shift (layer s) _))
  have middle := coupling_gap (μ:=μ) (ν:=ν) lip cap a (shortStep_pos n).le M I B
  change |scaledIntegral f a μ-scaledIntegral f a ν|≤_ at middle
  let E:=(∫z,f z ∂(s.law : Measure ℝ));let G:=(∫z,f z ∂(modeLaw n : Measure ℝ))
  have first : |E-scaledIntegral f a μ|≤L*a:=information_noise_gap lip cap s
  have last : |scaledIntegral f a ν-G|≤L*a:=gamma_noise_gap lip cap n
  have root : a*sqrt (dim n-variance (information s.density) (densityMeasure s.density))=sqrt (1-varianceFraction s) := by
    have dp : 0<dim n:=by unfold dim;positivity
    rw [varianceFraction,show 1-variance (information s.density) (densityMeasure s.density)/dim n=
        (dim n-variance (information s.density) (densityMeasure s.density))/dim n by field_simp,
      Real.sqrt_div' _ dp.le]
    change (sqrt (dim n))⁻¹*_= _/sqrt (dim n);ring
  change |E-G|≤_
  calc
    _=|(E-scaledIntegral f a μ)+((scaledIntegral f a μ-scaledIntegral f a ν)+(scaledIntegral f a ν-G))| := by congr 1;ring
    _≤|E-scaledIntegral f a μ|+(|scaledIntegral f a μ-scaledIntegral f a ν|+|scaledIntegral f a ν-G|) :=
      (abs_add_le ..).trans (add_le_add (le_refl _) (abs_add_le ..))
    _≤(L:ℝ)*a+((L:ℝ)*a*sqrt (dim n-variance (information s.density) (densityMeasure s.density))+(L:ℝ)*a) :=
      add_le_add first (add_le_add middle last)
    _=_ := by rw [mul_assoc,root];change _=L*(2*a+_);ring

/-- The central limit theorem at maximal variance fraction for arbitrary
sequences of log-concave densities in unbounded Euclidean dimensions. -/
theorem extremal_variance_clt {d : ℕ→ℕ} (s : ∀k,InformationSource (d k))
    (grow : Tendsto d atTop atTop) (extreme : Tendsto (fun k=>varianceFraction (s k)) atTop (𝓝 1)) :
    Tendsto (fun k=>(s k).law) atTop (𝓝 standardGaussian) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,cap⟩ ⟨L,lip⟩
  have g:=tendsto_iff_forall_lipschitz_integral_tendsto.mp (mode_clt.comp grow) f ⟨C,cap⟩ ⟨L,lip⟩
  let E (k):=∫z,f z ∂((s k).law : Measure ℝ)
  let G (k):=∫z,f z ∂(modeLaw (d k) : Measure ℝ)
  have vanish : Tendsto (fun k=>sqrt (1-varianceFraction (s k))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=1)).sub extreme)
  have speed : Tendsto (fun k=>(L:ℝ)*(2*shortStep (d k)+sqrt (1-varianceFraction (s k)))) atTop (𝓝 0) := by
    simpa using (((shortStep_limit.comp grow).const_mul 2).add vanish).const_mul (L:ℝ)
  have diff : Tendsto (fun k=>E k-G k) atTop (𝓝 0) := squeeze_zero_norm
    (fun k=>by simpa [E,G,Real.norm_eq_abs] using endpoint_integral_gap lip cap (s k)) speed
  simpa [E,G,Function.comp_def] using diff.add g

def standardizedLaw {n : ℕ} (s : InformationSource n) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨densityMeasure s.density,s.probability⟩ : ProbabilityMeasure (Space n)) (standardized s.density)

private theorem scaled_product (a : ℝ) (μ : ProbabilityMeasure ℝ) :
    ((diracProba a).prod μ).map (fun z : ℝ×ℝ=>z.1*z.2)=μ.map (a*·) := by
  apply Subtype.ext
  change ((Measure.dirac a).prod (μ : Measure ℝ)).map _=(μ : Measure ℝ).map _
  rw [Measure.dirac_prod,Measure.map_map (g:=fun z : ℝ×ℝ=>z.1*z.2) (measurable_fst.mul measurable_snd) measurable_prodMk_left]
  rfl

theorem scale_standardized {n : ℕ} (s : InformationSource n) :
    s.law.map ((sqrt (varianceFraction s))⁻¹*·)=standardizedLaw s := by
  apply Subtype.ext
  change ((densityMeasure s.density).map s.centered).map ((sqrt (varianceFraction s))⁻¹*·)=(densityMeasure s.density).map (standardized s.density)
  have mz : Measurable s.centered := (s.measurable.log.neg.sub measurable_const).div_const _
  rw [Measure.map_map (g:=fun x : ℝ=>(sqrt (varianceFraction s))⁻¹*x) (measurable_const.mul measurable_id) mz]
  congr 1;funext x
  have dp : 0<dim n:=by unfold dim;positivity
  simp only [Function.comp_apply,varianceFraction,Real.sqrt_div' _ dp.le,inv_div,InformationSource.centered,standardized]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr dp)]

/-- The Gaussian limit also holds with the actual standard deviation as denominator. -/
theorem standardized_extremal_clt {d : ℕ→ℕ} (s : ∀k,InformationSource (d k))
    (grow : Tendsto d atTop atTop) (extreme : Tendsto (fun k=>varianceFraction (s k)) atTop (𝓝 1)) :
    Tendsto (fun k=>standardizedLaw (s k)) atTop (𝓝 standardGaussian) := by
  let a (k : ℕ):=(sqrt (varianceFraction (s k)))⁻¹
  have ar : Tendsto a atTop (𝓝 1) := by
    have r : Tendsto (fun k=>sqrt (varianceFraction (s k))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp extreme
    simpa [a] using r.inv₀ (by norm_num)
  have h:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ar).prodMk_nhds (extremal_variance_clt s grow extreme))
  have g:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_fst.mul continuous_snd)
  change Tendsto (fun k=>((diracProba (a k)).prod (s k).law).map (fun z : ℝ×ℝ=>z.1*z.2)) atTop
    (𝓝 (((diracProba (1:ℝ)).prod standardGaussian).map (fun z : ℝ×ℝ=>z.1*z.2))) at g
  have ident : standardGaussian.map (fun x : ℝ=>x)=standardGaussian := by
    apply Subtype.ext;exact Measure.map_id
  simpa only [scaled_product,a,scale_standardized,one_mul,ident] using g

end InformationTransport
