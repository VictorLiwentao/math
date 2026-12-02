module
public import SolvedProblems.QuarticAggregationGrowth
public import SolvedProblems.QuarticAggregationFinite
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
@[expose] public section
noncomputable section
namespace QuarticAggregation
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
def repulsion (b r : ℝ) := if b=0 then log r else r^b/b
def separation {k : ℕ} (z : Space k × Space k) := dist z.1 z.2
def dilation {k : ℕ} (μ : Measure (Space k)) (t : ℝ) := μ.map (fun x => t • x)
theorem separation_nonnegative {k : ℕ} (z : Space k × Space k) : 0≤separation z := dist_nonneg
theorem separation_measurable (k : ℕ) : Measurable (@separation k) := measurable_fst.dist measurable_snd
theorem dilation_probability {k : ℕ} (μ : Measure (Space k)) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (dilation μ t) := by
  constructor
  rw [dilation,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem pair_energy_eq {k : ℕ} (b : ℝ) (μ : Measure (Space k)) [SFinite μ] :
    energy b μ=∫⁻z,cost b (separation z) ∂μ.prod μ :=
  (lintegral_prod _ ((cost_measurable b).comp (separation_measurable k)).aemeasurable).symm

theorem dilation_energy {k : ℕ} (b : ℝ) (μ : Measure (Space k)) [IsProbabilityMeasure μ] {t : ℝ} (tp : 0<t) :
    energy b (dilation μ t)=∫⁻z,cost b (t*separation z) ∂μ.prod μ := by
  letI := dilation_probability μ t
  rw [pair_energy_eq,dilation,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    lintegral_map (f:=fun z : Space k×Space k => cost b (separation z)) ((cost_measurable b).comp (separation_measurable k)) (by fun_prop)]
  apply lintegral_congr
  intro z
  simp [separation,dist_smul₀,abs_of_pos tp]

theorem pair_regular {k : ℕ} {b : ℝ} {μ : Measure (Space k)} [IsProbabilityMeasure μ] (en : energy b μ<⊤) :
    ∀ᵐ z ∂μ.prod μ,separation z≠0 ∨ 0<b := by
  rw [pair_energy_eq] at en
  filter_upwards [ae_lt_top ((cost_measurable b).comp (separation_measurable k)) en.ne] with z hz
  change cost b (separation z)<⊤ at hz
  by_contra! h
  rw [h.1,cost_zero_infinite h.2] at hz
  exact hz.false

theorem finite_pair_moments {k : ℕ} {b : ℝ} (bl : b<4) {μ : Measure (Space k)} [IsProbabilityMeasure μ]
    (en : energy b μ<⊤) :
    Integrable (fun z => (separation z)^4) (μ.prod μ) ∧ Integrable (fun z => repulsion b (separation z)) (μ.prod μ) := by
  let τ := μ.prod μ
  have reg := pair_regular en
  rw [pair_energy_eq] at en
  have ci : Integrable (fun z => (cost b (separation z)).toReal) τ :=
    integrable_toReal_of_lintegral_ne_top ((cost_measurable b).comp (separation_measurable k)).aemeasurable en.ne
  obtain ⟨C,hC⟩ := cost_coercive bl
  have fourth : Integrable (fun z => separation z^4) τ := by
    apply ((integrable_const C).add (ci.const_mul 8)).mono'
    · exact ((separation_measurable k).pow_const 4).aestronglyMeasurable
    · exact .of_forall (fun z => by simpa [Real.norm_of_nonneg (pow_nonneg (separation_nonnegative z) 4)] using hC _ (separation_nonnegative z))
  refine ⟨fourth,((fourth.div_const 4).sub (ci.add (integrable_const (raw b 1)))).congr ?_⟩
  filter_upwards [reg] with z hz
  change separation z^4/4-((cost b (separation z)).toReal+raw b 1)=repulsion b (separation z)
  rw [cost_real_eq bl (separation_nonnegative z) hz]
  unfold repulsion raw
  ring

def scaleValue (b A B t : ℝ) := t^4*A/4-(if b=0 then log t+B else t^b*B)-raw b 1
theorem scale_energy_formula {k : ℕ} {b : ℝ} (bl : b<4) {μ : Measure (Space k)} [IsProbabilityMeasure μ]
    (en : energy b μ<⊤) {t : ℝ} (tp : 0<t) :
    let τ := μ.prod μ
    let A := ∫z,(separation z)^4 ∂τ
    let B := ∫z,repulsion b (separation z) ∂τ
    energy b (dilation μ t)=ENNReal.ofReal (scaleValue b A B t) ∧ 0≤scaleValue b A B t := by
  intro τ A B
  obtain ⟨qi,ri⟩ := finite_pair_moments bl en
  let Q (z : Space k × Space k) := (t^4/4)*separation z^4
  let R (z : Space k × Space k) := if b=0 then log t+repulsion b (separation z) else t^b*repulsion b (separation z)
  have qInt : Integrable Q τ := qi.const_mul _
  have rInt : Integrable R τ := by
    by_cases bz : b=0
    · simpa [R,bz] using (integrable_const (log t)).add ri
    · simpa [R,bz] using ri.const_mul (t^b)
  have pteq : ∀ᵐ z ∂τ,cost b (t*separation z)=ENNReal.ofReal (Q z-R z-raw b 1) ∧ 0≤Q z-R z-raw b 1 := by
    filter_upwards [pair_regular en] with z hz
    have reg : t*separation z≠0 ∨ 0<b := hz.imp_left (mul_ne_zero tp.ne')
    have rn := mul_nonneg tp.le (separation_nonnegative z)
    have eq : raw b (t*separation z)=Q z-R z := by
      by_cases bz : b=0
      · have nz := hz.resolve_right (by simp [bz])
        simp [raw,repulsion,Q,R,bz,mul_pow,log_mul tp.ne' nz];ring
      · simp [raw,repulsion,Q,R,bz,mul_pow,mul_rpow tp.le (separation_nonnegative z)];ring
    have ok := cost_real_eq bl rn reg
    rw [eq] at ok
    refine ⟨?_,ok ▸ ENNReal.toReal_nonneg⟩
    rw [cost,if_neg (by rcases reg with h|h <;> simp [*]),eq]
  have q : (∫z,Q z ∂τ)=(t^4/4)*A := integral_const_mul _ _
  have rr : (∫z,R z ∂τ)=if b=0 then log t+B else t^b*B := by
    by_cases bz : b=0
    · simp only [R,if_pos bz,B]
      rw [integral_add (μ:=τ) (integrable_const (log t)) (show Integrable (fun z => repulsion b (separation z)) τ from ri),integral_const,probReal_univ,one_smul]
    · simp only [R,if_neg bz,integral_const_mul,B]
  have eq : (∫z,Q z-R z-raw b 1 ∂τ)=scaleValue b A B t := by
    have diff : Integrable (fun z => Q z-R z) τ := qInt.sub rInt
    rw [integral_sub diff (integrable_const _),integral_sub qInt rInt,q,rr]
    simp only [scaleValue,integral_const,probReal_univ,one_smul]
    ring
  refine ⟨?_,eq ▸ integral_nonneg_of_ae (pteq.mono (fun _ h => h.2))⟩
  have diff2 : Integrable (fun z => Q z-R z-raw b 1) τ := (qInt.sub rInt).sub (integrable_const _)
  rw [dilation_energy b μ tp,lintegral_congr_ae (pteq.mono (fun _ h => h.1)),
    ←ofReal_integral_eq_lintegral_ofReal diff2 (pteq.mono (fun _ h => h.2)),eq]
end QuarticAggregation
