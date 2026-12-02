module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Bases
public import Mathlib.Logic.Equiv.Nat
@[expose] public section
noncomputable section
namespace HypergraphBaire
open Set TopologicalSpace MeasurableSpace Classical
variable {C Z : Type*} [MeasurableSpace C] [TopologicalSpace Z] [SecondCountableTopology Z]
abbrev Basis (Z : Type*) [TopologicalSpace Z] [SecondCountableTopology Z] := countableBasis Z

/-- Borel parameter sets indicate which members of a fixed countable basis are
active. This codes an open subset of each section. -/
structure OpenCode (C Z : Type*) [MeasurableSpace C] [TopologicalSpace Z] [SecondCountableTopology Z] where
  active : Basis Z → Set C
  measurable : ∀ i,MeasurableSet (active i)

def OpenCode.sectionSet (A : OpenCode C Z) (c : C) : Set Z := {z | ∃ i,c ∈ A.active i ∧ z ∈ i.val}

theorem OpenCode.isOpen_section (A : OpenCode C Z) (c : C) : IsOpen (A.sectionSet c) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨i,hc,hz⟩
  exact ⟨i.val,fun y hy => ⟨i,hc,hy⟩,isOpen_of_mem_countableBasis i.prop,hz⟩

def full : OpenCode C Z := ⟨fun _ => univ,fun _ => MeasurableSet.univ⟩
def emptyCode : OpenCode C Z := ⟨fun _ => ∅,fun _ => MeasurableSet.empty⟩
theorem section_full (c : C) : (full : OpenCode C Z).sectionSet c=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨B,hB,hz,_⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open (mem_univ z) isOpen_univ
  exact ⟨⟨B,hB⟩,mem_univ _,hz⟩

def unionCode (A : ℕ → OpenCode C Z) : OpenCode C Z :=
  ⟨fun i => ⋃ n,(A n).active i,fun i => MeasurableSet.iUnion fun n => (A n).measurable i⟩

theorem section_union (A : ℕ → OpenCode C Z) (c : C) :
    (unionCode A).sectionSet c = ⋃ n,(A n).sectionSet c := by
  ext z; simp only [OpenCode.sectionSet,unionCode,mem_setOf_eq,mem_iUnion]
  aesop

def outside (A : OpenCode C Z) : OpenCode C Z :=
  ⟨fun i => ⋂ j : Basis Z,if Disjoint i.val j.val then univ else (A.active j)ᶜ,
    fun _ => MeasurableSet.iInter fun j => by split <;> first | exact MeasurableSet.univ | exact (A.measurable j).compl⟩

theorem outside_active (A : OpenCode C Z) (i : Basis Z) (c : C) :
    c ∈ (outside A).active i ↔ Disjoint i.val (A.sectionSet c) := by
  simp only [outside,mem_iInter,disjoint_left,OpenCode.sectionSet,mem_setOf_eq]
  constructor
  · intro h x hx ⟨j,hj,hj'⟩
    specialize h j
    split at h
    · rename_i dis
      exact dis hx hj'
    · exact h hj
  · intro h j
    split
    · trivial
    · rename_i hn
      push_neg at hn
      obtain ⟨x,hx,hj⟩ := hn
      exact fun ha => h hx ⟨j,ha,hj⟩

theorem section_outside (A : OpenCode C Z) (c : C) :
    (outside A).sectionSet c=interior (A.sectionSet c)ᶜ := by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    apply interior_maximal (fun y hy => disjoint_left.mp ((outside_active A i c).mp hi) hy)
      (isOpen_of_mem_countableBasis i.prop) hz
  · intro hz
    obtain ⟨B,hB,zB,sub⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hz isOpen_interior
    exact ⟨⟨B,hB⟩,(outside_active ..).mpr (disjoint_left.mpr fun y hy => interior_subset (sub hy)),zB⟩

def regular (A : OpenCode C Z) : OpenCode C Z :=
  ⟨fun i => A.active i ∪ (outside A).active i,fun i => (A.measurable i).union ((outside A).measurable i)⟩

theorem section_regular (A : OpenCode C Z) (c : C) :
    (regular A).sectionSet c = A.sectionSet c ∪ interior (A.sectionSet c)ᶜ := by
  rw [←section_outside]
  ext z
  simp only [regular,OpenCode.sectionSet,mem_setOf_eq,mem_union]
  aesop

theorem regular_dense (A : OpenCode C Z) (c : C) : Dense ((regular A).sectionSet c) := by
  rw [section_regular]
  apply dense_iff_inter_open.mpr
  intro U op une
  by_cases dis : Disjoint U (A.sectionSet c)
  · obtain ⟨z,hz⟩ := une
    exact ⟨z,hz,Or.inr <| interior_maximal (fun y hy => disjoint_left.mp dis hy) op hz⟩
  · obtain ⟨z,hz,ha⟩ := not_disjoint_iff_nonempty_inter.mp dis
    exact ⟨z,hz,Or.inl ha⟩

structure Approximation (S : Set (C × Z)) where
  value : OpenCode C Z
  denseSets : ℕ → OpenCode C Z
  dense : ∀ n c,Dense ((denseSets n).sectionSet c)
  agrees : ∀ c z,(∀ n,z ∈ (denseSets n).sectionSet c) → ((c,z) ∈ S ↔ z ∈ value.sectionSet c)

def Approximation.compl {S : Set (C × Z)} (A : Approximation S) : Approximation Sᶜ where
  value := outside A.value
  denseSets := fun n => match n with | 0 => regular A.value | k+1 => A.denseSets k
  dense := fun n c => by cases n with | zero => exact regular_dense A.value c | succ k => exact A.dense k c 
  agrees := by
    intro c z h
    have reg := h 0
    change z ∈ (regular A.value).sectionSet c at reg
    rw [section_regular] at reg
    have eq := A.agrees c z (fun k => h (k+1))
    rw [section_outside]
    change (c,z) ∉ S ↔ _
    constructor
    · intro notS; exact reg.resolve_left fun hv => notS (eq.mpr hv)
    · exact fun outside' hS => interior_subset outside' (eq.mp hS)

def Approximation.union {S : ℕ → Set (C × Z)} (A : ∀ n,Approximation (S n)) :
    Approximation (⋃ n,S n) where
  value := unionCode fun n => (A n).value
  denseSets := fun k => (A k.unpair.1).denseSets k.unpair.2
  dense := fun k c => (A _).dense _ c
  agrees := by
    intro c z h
    rw [section_union]
    simp only [mem_iUnion]
    apply exists_congr
    intro n
    apply (A n).agrees c z
    intro i
    exact Eq.mp (congrArg (fun p : ℕ × ℕ => z ∈ ((A p.1).denseSets p.2).sectionSet c) (Nat.unpair_pair n i))
      (h (Nat.pair n i))

end HypergraphBaire
