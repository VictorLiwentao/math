module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace LensMedian
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
/-- Everywhere bounded measurable real function. -/
structure BFun (A : Type*) [MeasurableSpace A] where
  fn : A→ℝ
  meas : Measurable fn
  bound : ∃ K : ℝ, ∀ a, ‖fn a‖≤K
instance : CoeFun (BFun A) (fun _ => A→ℝ) := ⟨BFun.fn⟩
theorem BFun.integrable (f : BFun A) (P : Measure A) [IsFiniteMeasure P] : Integrable f P := by
  obtain ⟨K,h⟩ := f.bound
  exact (integrable_const K).mono' f.meas.aestronglyMeasurable (ae_of_all _ h)
def BFun.comp (f : BFun B) (h : A→B) (hm : Measurable h) : BFun A :=
  ⟨fun x=>f (h x),f.meas.comp hm,by obtain ⟨K,hK⟩ := f.bound;exact ⟨K,fun x=>hK (h x)⟩⟩
def BFun.mean (f : BFun (A×B)) (Q : Measure B) [IsProbabilityMeasure Q] : BFun A :=
  ⟨fun a=>∫ b,f (a,b) ∂Q,f.meas.stronglyMeasurable.integral_prod_right'.measurable,by
    obtain ⟨K,h⟩ := f.bound
    refine ⟨K,fun a=>(norm_integral_le_integral_norm _).trans ?_⟩
    exact (integral_mono ((f.comp (fun b=>(a,b)) (by fun_prop)).integrable Q).norm (integrable_const K) (fun b=>h (a,b))).trans_eq (by simp)⟩
theorem BFun.swap (f : BFun (A×B)) (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫ a,∫ b,f (a,b) ∂Q ∂P)=∫ b,∫ a,f (a,b) ∂P ∂Q := integral_integral_swap (f.integrable (P.prod Q))
def event (E : Set A) (hm : MeasurableSet E) : BFun A :=
  ⟨E.indicator (fun _=>1),measurable_const.indicator hm,⟨1,fun a=>by by_cases h:a∈E <;> simp [Set.indicator,h]⟩⟩
def mix (e : ℝ) (P Q : Measure A) : Measure A :=
  P.withDensity (fun _=>ENNReal.ofReal (1-e)) + Q.withDensity (fun _=>ENNReal.ofReal e)
theorem mix_eq (e : ℝ) (P Q : Measure A) :
    mix e P Q=ENNReal.ofReal (1-e) • P + ENNReal.ofReal e • Q := by rw [mix,withDensity_const,withDensity_const]
theorem mix_prob {e : ℝ} (he : e∈Icc 0 1) (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mix e P Q) := by
  constructor
  rw [mix_eq,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add (sub_nonneg.mpr he.2) he.1];simp
theorem BFun.integral_mix (f : BFun A) {e : ℝ} (he : e∈Icc 0 1) (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫ x, f x ∂mix e P Q)=(1-e)*(∫ x,f x ∂P)+e*(∫ x,f x ∂Q) := by
  rw [mix_eq,integral_add_measure ((f.integrable P).smul_measure ENNReal.ofReal_ne_top) ((f.integrable Q).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr he.2),ENNReal.toReal_ofReal he.1]
  rfl
end LensMedian
