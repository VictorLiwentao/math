module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import SolvedProblems.HypergraphTrees
@[expose] public section
noncomputable section
namespace HypergraphFusion
open Set Classical
theorem cyl_open (w : Word) : IsOpen (cyl w) := by
  have eq : cyl w = (Finset.range w.1 : Set ℕ).pi (fun i => {tip w i}) := by
    ext z; simp [cyl,cylinderAt]
  rw [eq]
  exact isOpen_set_pi (Finset.range w.1).finite_toSet fun i _ => isOpen_discrete _

theorem word_in_open {U : Set D} (op : IsOpen U) {x : D} (hx : x ∈ U) (m : ℕ) :
    ∃ w : Word,m≤w.1 ∧ x∈cyl w ∧ cyl w ⊆ U := by
  obtain ⟨F,V,hV,sub⟩ := isOpen_pi_iff.mp op _ hx
  obtain ⟨n,hn⟩ := Finset.bddAbove F
  let k := max m (n+1)
  refine ⟨cut x k,le_max_left ..,?_,?_⟩
  · rw [cyl_cut]; exact fun _ _ => rfl
  · rw [cyl_cut]
    exact fun y hy => sub fun i hi => (hy i <| (Nat.lt_succ_of_le (hn hi)).trans_le (le_max_right ..)) ▸ (hV i hi).2

def box {I : Type*} (w : I → Word) := univ.pi (fun i => cyl (w i))

theorem box_open {I : Type*} [Finite I] (w : I → Word) : IsOpen (box w) :=
  isOpen_set_pi finite_univ fun i _ => cyl_open _

theorem box_mem {I : Type*} {w : I → Word} {x : I → D} : x ∈ box w ↔ ∀ i,x i ∈ cyl (w i) := by
  simp [box]

theorem box_nonempty {I : Type*} (w : I → Word) : (box w).Nonempty :=
  ⟨fun i => tip (w i),box_mem.mpr fun i => fun _ _ => rfl⟩

theorem box_refine {I : Type*} [Finite I] {U : Set (I→D)} (op : IsOpen U) {x : I→D}
    (hx : x∈U) (old : I→Word) (h : x∈box old) :
    ∃ w : I→Word,(∀ i,Refines (w i) (old i)) ∧ x∈box w ∧ box w ⊆ U := by
  obtain ⟨v,vo,vs⟩ := isOpen_pi_iff'.mp op x hx
  choose w len mem sub using fun i => word_in_open ((vo i).1.inter (cyl_open _))
    (show x i ∈ v i ∩ cyl (old i) from ⟨(vo i).2,box_mem.mp h i⟩) (old i).1
  exact ⟨w,fun i => ⟨len i,(sub i).trans inter_subset_right⟩,box_mem.mpr mem,
    fun y hy => vs fun i _ => (sub i (box_mem.mp hy i)).1⟩

end HypergraphFusion
