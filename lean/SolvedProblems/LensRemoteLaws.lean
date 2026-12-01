module
public import SolvedProblems.LensCleanCircle
@[expose] public section
noncomputable section
namespace LensMedian.Remote
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology
variable {c : Bool} {m : ℕ}
def cleanLaw (c : Bool) (m : ℕ) : Measure (World c m) := U.map World.clean
instance clean_prob (c : Bool) (m : ℕ) : IsProbabilityMeasure (cleanLaw c m) :=
  (Measure.isProbabilityMeasure_map_iff (clean_isometry c m).continuous.measurable.aemeasurable).mpr inferInstance
theorem int_clean {f : World c m→ℝ} (hf : Measurable f) :
    (∫ a,f a ∂cleanLaw c m)=∫ a,f (World.clean a) ∂U :=
  integral_map (clean_isometry c m).continuous.measurable.aemeasurable hf.aestronglyMeasurable
def leaf (c : Bool) (n : ℕ) (i : Fin m×Bool) : World c m := .far (n,some i)
def hub (c : Bool) (m n : ℕ) : World c m := .far (n,none)
def countLabels (m : ℕ) : ℝ := 2*m
theorem count_pos [NeZero m] : 0<countLabels m := by unfold countLabels; positivity [Nat.pos_of_ne_zero (NeZero.ne m)]
def dirtyLaw (c : Bool) (m n : ℕ) : Measure (World c m) :=
  ENNReal.ofReal (countLabels m)⁻¹ • ∑ i : Fin m×Bool, Measure.dirac (leaf c n i)
theorem int_dirty (n : ℕ) (f : World c m→ℝ) :
    (∫ a,f a ∂dirtyLaw c m n)=(countLabels m)⁻¹*∑ i : Fin m×Bool,f (leaf c n i) := by
  rw [dirtyLaw,integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_ofReal (show 0≤(countLabels m)⁻¹ by unfold countLabels;positivity)]
instance dirty_prob (c : Bool) (m n : ℕ) [NeZero m] : IsProbabilityMeasure (dirtyLaw c m n) := by
  constructor
  rw [dirtyLaw,Measure.smul_apply,Measure.finsetSum_apply _ _ Set.univ]
  simp only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,smul_eq_mul]
  rw [show (↑(m*2):ℝ≥0∞)=ENNReal.ofReal (countLabels m) by simp [countLabels,mul_comm]]
  rw [←ENNReal.ofReal_mul (by positivity [(count_pos (m:=m))]),inv_mul_cancel₀ (count_pos (m:=m)).ne',ENNReal.ofReal_one]
theorem clean_compact (c : Bool) (m : ℕ) : ∃ K : Set (World c m), IsCompact K ∧ ∀ᵐ x ∂cleanLaw c m,x∈K := by
  let K := range (@World.clean c m)
  have h : IsCompact K := isCompact_range (clean_isometry c m).continuous
  refine ⟨K,h,?_⟩
  exact (clean_isometry c m).isClosedEmbedding.measurableEmbedding.ae_map_iff.mpr (ae_of_all _ fun x=>mem_range_self x)
instance clean_atomless (c : Bool) (m : ℕ) : NullSingletonClass (cleanLaw c m) := by
  constructor;intro x
  rw [cleanLaw,Measure.map_apply (clean_isometry c m).continuous.measurable (measurableSet_singleton _)]
  cases x with
  | clean x => simpa [Set.preimage] using (measure_singleton x : U {x}=0)
  | far p => simp [Set.preimage]
theorem clean_ae {p : World c m→Prop} :
    (∀ᵐ x ∂cleanLaw c m,p x) ↔ ∀ᵐ x ∂U,p (.clean x) :=
  (clean_isometry c m).isClosedEmbedding.measurableEmbedding.ae_map_iff
theorem noTie_clean (c : Bool) (m : ℕ) : NoLongestTie (cleanLaw c m) := by
  unfold NoLongestTie
  simp_rw [clean_ae]
  exact circle_no_tie
end LensMedian.Remote
