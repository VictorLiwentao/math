module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import SolvedProblems.HypergraphSectionCodes
@[expose] public section
noncomputable section
namespace HypergraphBaire
open Set TopologicalSpace MeasurableSpace Classical

variable {C Z : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C]
  [BorelSpace C] [TopologicalSpace Z] [SecondCountableTopology Z]
def ofOpen (U : Set (C × Z)) : OpenCode C Z :=
  ⟨fun i => ⋃ j : Basis C,if j.val ×ˢ i.val ⊆ U then j.val else ∅,
   fun _ => MeasurableSet.iUnion fun j => by split <;> first |
     exact (isOpen_of_mem_countableBasis j.prop).measurableSet | exact MeasurableSet.empty⟩

theorem section_ofOpen {U : Set (C × Z)} (op : IsOpen U) (c : C) (z : Z) :
    z ∈ (ofOpen U).sectionSet c ↔ (c,z) ∈ U := by
  constructor
  · rintro ⟨i,h,zi⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    split at hj
    · rename_i sub; exact sub ⟨hj,zi⟩
    · exact hj.elim
  · intro h
    obtain ⟨_,⟨u,hu,v,hv,rfl⟩,⟨cu,zv⟩,sub⟩ := ((isBasis_countableBasis C).prod
      (isBasis_countableBasis Z)).exists_subset_of_mem_open h op
    exact ⟨⟨v,hv⟩,mem_iUnion.mpr ⟨⟨u,hu⟩,by simpa [sub] using cu⟩,zv⟩

theorem borel_approximation [MeasurableSpace Z] [BorelSpace Z] {S : Set (C × Z)} (h : MeasurableSet S) :
    Nonempty (Approximation S) := by
  rw [BorelSpace.measurable_eq (α:=C × Z), borel] at h
  refine generateFrom_induction {s | IsOpen s} _ ?_ ?_ ?_ ?_ S h
  · intro U op _
    exact ⟨ofOpen U,fun _ => full,fun _ c => by rw [section_full]; exact dense_univ,
      fun c z _ => (section_ofOpen op c z).symm⟩
  · exact ⟨ofOpen ∅,fun _ => full,fun _ c => by rw [section_full]; exact dense_univ,
      fun c z _ => (section_ofOpen isOpen_empty c z).symm⟩
  · rintro U _ ⟨A⟩; exact ⟨A.compl⟩
  · intro U _ hU; exact ⟨Approximation.union fun n => (hU n).some⟩

end HypergraphBaire
