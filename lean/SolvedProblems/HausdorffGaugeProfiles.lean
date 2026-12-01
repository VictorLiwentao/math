module

public import SolvedProblems.CantorProfileMass
public import SolvedProblems.CantorProfileContinuity
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
noncomputable section
namespace CantorProfile
open Set Filter Topology MeasureTheory Cardinal
open scoped Cardinal ENNReal NNReal

/-- Gauges on positive radii, with the continuous zero extension on the
nonpositive half-line. -/
abbrev Gauge := ℝ→ℝ

def Valid (h : Gauge) : Prop :=
  Continuous h ∧ Monotone h ∧ (∀r≤0,h r=0) ∧ ∀r>0,0<h r

def named (s : Branch) : Gauge := gauge (positions s)

theorem named_valid (s : Branch) : Valid (named s) := by
  refine ⟨gauge_continuous (positions_infinite s),gauge_mono _,?_,fun _ h=>gauge_pos _ h⟩
  intro r hr
  simpa [named,gauge,costLine,max_eq_left hr] using gauge_zero (positions_infinite s)

def gaugeMeasure (h : Gauge) : Measure ℝ :=
  Measure.mkMetric (fun r=>if r=⊤ then ⊤ else ENNReal.ofReal (h r.toReal))

def profile (E : Set ℝ) : Set Gauge := {h | Valid h ∧ 0<gaugeMeasure h E}
def coded (S : Set Branch) := ⋃s∈S,fiber (positions s)

theorem test_read (S : Set Branch) (s : Branch) : named s∈profile (coded S) ↔ s∈S := by
  constructor
  · intro positive
    by_contra missing
    have subset : coded S ⊆ ⋃t : Branch,⋃ (_ : t≠s),fiber (positions t) := by
      apply Set.iUnion_subset;intro t;apply Set.iUnion_subset;intro ht
      exact Set.subset_iUnion_of_subset t (Set.subset_iUnion_of_subset (show t≠s from fun e=>missing (e▸ht)) Subset.rfl)
    have z:=measure_mono_null subset (all_other_null s)
    exact ne_of_gt (show 0<H (positions s) (coded S) from positive.2) z
  · intro mem
    refine ⟨named_valid s,?_⟩
    exact (fiber_positive (positions_infinite s)).trans_le
      (measure_mono (μ:=H (positions s)) (Set.subset_iUnion_of_subset s (Set.subset_iUnion_of_subset mem Subset.rfl)))

theorem profile_mono : Monotone profile := fun _ _ inc _ pos=>⟨pos.1,pos.2.trans_le (measure_mono inc)⟩

def profileEmbedding : Set Branch ↪o Set Gauge :=
  OrderEmbedding.ofMapLEIff (fun S=>profile (coded S)) (by
    intro S T
    constructor
    · intro h s hs;exact (test_read T s).mp (h ((test_read S s).mpr hs))
    · intro h
      apply profile_mono
      apply Set.iUnion_subset;intro s;apply Set.iUnion_subset;intro hs
      exact Set.subset_iUnion_of_subset s (Set.subset_iUnion_of_subset (h hs) Subset.rfl))

/-- Inclusion of the arbitrary coded sets' profiles reflects and preserves
inclusion of the corresponding sets of branches. -/
theorem exact_order (S T : Set Branch) :
    profile (coded S)⊆profile (coded T) ↔ S⊆T :=
  profileEmbedding.le_iff_le

/-- The separated family consists of real compact sets in the unit interval
and continuous positive gauges. The null conclusion concerns the entire
union of the other fibers, including arbitrary nonmeasurable subunions. -/
theorem separated_gauges :
    ∃(K : Branch→Set ℝ) (h : Branch→Gauge),∀s,
      Valid (h s) ∧ IsCompact (K s) ∧ K s⊆Set.Icc 0 1 ∧
      0<gaugeMeasure (h s) (K s) ∧ gaugeMeasure (h s) (K s)<⊤ ∧
      gaugeMeasure (h s) (⋃t : Branch,⋃ (_ : t≠s),K t)=0 := by
  exact ⟨fun s=>fiber (positions s),named,fun s=>⟨named_valid s,fiber_compact _,fiber_unit _,
    fiber_positive (positions_infinite s),(fiber_finite _).trans_lt (by norm_num),all_other_null s⟩⟩

/-- The range of the Hausdorff gauge profile on arbitrary real subsets has
cardinality two to the continuum. -/
theorem profile_cardinality : #(Set.range profile)=2^𝔠 := by
  have cb : #Branch=𝔠 := by
    change #(ℕ→Bool)=2^ℵ₀
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id,Cardinal.mk_nat,Cardinal.mk_bool]
  let f (S : Set Branch) : Set.range profile:=⟨profileEmbedding S,⟨coded S,rfl⟩⟩
  have inj : Function.Injective f := fun S T h=>profileEmbedding.injective (congrArg Subtype.val h)
  apply le_antisymm
  · simpa only [Cardinal.mk_set,Cardinal.mk_real] using (Cardinal.mk_range_le (f:=profile))
  · simpa only [Cardinal.mk_set,cb] using Cardinal.mk_le_of_injective inj

end CantorProfile
