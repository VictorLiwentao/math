module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

namespace MeasurableDilworth

open MeasureTheory Set
open scoped unitInterval

/-- Two vertices at each height. The measurable sets have a Borel first
section and separate the two points in at most countably many fibers. -/
structure Vertex where
  height : I
  tag : Bool

def lower (t : I) : Vertex := ⟨t,false⟩
def upper (t : I) : Vertex := ⟨t,true⟩

def disagreement (s : Set Vertex) : Set I :=
  {t | ¬ (lower t ∈ s ↔ upper t ∈ s)}

def VertexMeasurable (s : Set Vertex) : Prop :=
  MeasurableSet (lower ⁻¹' s) ∧ (disagreement s).Countable

theorem vertex_empty : VertexMeasurable ∅ := by
  refine ⟨MeasurableSet.empty,Set.countable_empty.mono ?_⟩
  exact fun _ hx => False.elim (hx Iff.rfl)

theorem vertex_compl (s : Set Vertex) (h : VertexMeasurable s) : VertexMeasurable sᶜ :=
  ⟨h.1.compl,h.2.mono (fun _ hx eq => hx (not_congr eq))⟩

theorem vertex_iUnion (f : ℕ → Set Vertex) (hf : ∀ n, VertexMeasurable (f n)) :
    VertexMeasurable (⋃ n, f n) := by
  refine ⟨?_,(countable_iUnion (fun n => (hf n).2)).mono ?_⟩
  · rw [preimage_iUnion]
    exact MeasurableSet.iUnion fun n => (hf n).1
  · intro x hx
    by_contra h
    have agree (n) : lower x ∈ f n ↔ upper x ∈ f n := by
      by_contra hn
      exact h (mem_iUnion.mpr ⟨n,hn⟩)
    exact hx (mem_iUnion.trans ((exists_congr agree).trans mem_iUnion.symm))

instance : MeasurableSpace Vertex where
  MeasurableSet' := VertexMeasurable
  measurableSet_empty := vertex_empty
  measurableSet_compl := vertex_compl
  measurableSet_iUnion := vertex_iUnion

theorem lower_measurable : Measurable lower := fun _ hs => hs.1

theorem height_measurable : Measurable Vertex.height := by
  intro s hs
  exact ⟨hs,by simp [disagreement,lower,upper]⟩

noncomputable def law : Measure Vertex := (volume : Measure I).map lower

instance : IsProbabilityMeasure law where
  measure_univ := by rw [law,Measure.map_apply lower_measurable MeasurableSet.univ,preimage_univ,measure_univ]

/-- The height distribution is Lebesgue measure on the unit interval. -/
theorem height_law : law.map Vertex.height = (volume : Measure I) := by
  rw [law,Measure.map_map height_measurable lower_measurable]
  exact Measure.map_id

theorem countable_fibers_null {E : Set I} (h : E.Countable) : law (Vertex.height ⁻¹' E) = 0 := by
  rw [← Measure.map_apply height_measurable h.measurableSet,height_law]
  exact h.measure_zero _

instance : NullSingletonClass law where
  measure_singleton x := measure_mono_null (fun y hy => by simp [Set.mem_singleton_iff.mp hy])
    (countable_fibers_null (Set.countable_singleton x.height))

/-- Countably many measurable tests can distinguish the two tags on only
countably many heights. -/
theorem countable_test_support (S : ℕ → Set Vertex) (meas : ∀ n, MeasurableSet (S n)) :
    ∃ E : Set I, E.Countable ∧ ∀ t ∉ E, ∀ n, lower t ∈ S n ↔ upper t ∈ S n := by
  refine ⟨⋃ n, disagreement (S n),countable_iUnion (fun n => (meas n).2),?_⟩
  intro t ht n
  by_contra ne
  exact ht (mem_iUnion.mpr ⟨n,ne⟩)

def Before (x y : Vertex) := x.height < y.height

theorem before_measurable : MeasurableSet {p : Vertex × Vertex | Before p.1 p.2} :=
  measurableSet_lt (height_measurable.comp measurable_fst) (height_measurable.comp measurable_snd)

def Chain (s : Set Vertex) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Before x y ∨ Before y x

def Antichain (s : Set Vertex) := ∀ x ∈ s, ∀ y ∈ s, ¬Before x y

theorem width_two : (∀ s, Antichain s → Set.InjOn Vertex.tag s) ∧
    ∃ x y : Vertex, x ≠ y ∧ Antichain {x,y} := by
  constructor
  · intro s ha x hx y hy eq
    obtain ⟨i,e⟩ := x
    obtain ⟨j,f⟩ := y
    have ij := le_antisymm (le_of_not_gt (ha _ hy _ hx)) (le_of_not_gt (ha _ hx _ hy))
    cases ij
    cases eq
    rfl
  · refine ⟨lower 0,upper 0,(fun e => Bool.false_ne_true (congrArg Vertex.tag e)),?_⟩
    intro x hx y hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy <;>
      simp_all [Before,lower,upper]

theorem measurable_chain_null {s : Set Vertex} (hs : MeasurableSet s) (chain : Chain s) : law s = 0 := by
  rw [law,Measure.map_apply lower_measurable hs]
  apply Set.Countable.measure_zero
  apply hs.2.mono
  intro t ht agree
  have both := chain _ ht _ (agree.mp ht) (by intro e; have := congrArg Vertex.tag e; contradiction)
  exact both.elim (lt_irrefl t) (lt_irrefl t)

theorem completed_chain_null {s : Set Vertex} (hs : NullMeasurableSet s law) (chain : Chain s) :
    law s = 0 := by
  obtain ⟨t,ts,tm,e⟩ := hs.exists_measurable_subset_ae_eq
  exact (measure_congr e).symm.trans (measurable_chain_null tm (fun x hx y hy => chain x (ts hx) y (ts hy)))

/-- Counterexample to Conjecture 3 for ordered probability spaces. Every
countable family of measurable chains has null union, even in the completion. -/
theorem no_conull_decomposition :
    (∀ x, ¬Before x x) ∧ (∀ x y z, Before x y → Before y z → Before x z) ∧
    MeasurableSet {p : Vertex × Vertex | Before p.1 p.2} ∧
    (∀ s, Antichain s → Set.InjOn Vertex.tag s) ∧
    (∃ x y : Vertex, x ≠ y ∧ Antichain {x,y}) ∧
    ∀ S : ℕ → Set Vertex, (∀ n, NullMeasurableSet (S n) law) → (∀ n, Chain (S n)) →
      law (⋃ n, S n) = 0 ∧ law (⋃ n, S n)ᶜ = 1 := by
  refine ⟨fun x => lt_irrefl _,fun _ _ _ => lt_trans,before_measurable,width_two.1,width_two.2,?_⟩
  intro S meas chain
  have hz := measure_iUnion_null (fun n => completed_chain_null (meas n) (chain n))
  exact ⟨hz,by rw [measure_compl₀ (NullMeasurableSet.iUnion meas) (measure_ne_top law _),hz,measure_univ,tsub_zero]⟩

end MeasurableDilworth
