module

public import SolvedProblems.HypergraphCantorWords
@[expose] public section
noncomputable section
namespace HypergraphFusion
open Set Classical
abbrev Constraint (arity : ℕ→ℕ) (n : ℕ) := Σ j : Fin (n+1),Fin (arity j) ↪ Level (n+1)

def InOne {k : ℕ} (G : Set (Set (Fin k→D))) (w : Fin k→Word) := ∃ B ∈ G,box w⊆B

theorem inOne_mono {k : ℕ} {G : Set (Set (Fin k→D))} {u w : Fin k→Word}
    (ref : ∀ i,Refines (u i) (w i)) : InOne G w → InOne G u := by
  rintro ⟨B,hB,sub⟩
  exact ⟨B,hB,fun y hy => sub (box_mem.mpr fun i => (ref i).2 (box_mem.mp hy i))⟩

/-- Shrink a finite array of cylinders until the specified distinct coordinates
are contained in a single member of the dense open union. -/
theorem one_requirement {I : Type*} [Finite I] {k : ℕ} (G : Set (Set (Fin k→D)))
    (opened : ∀ B ∈ G,IsOpen B) (dense : Dense (⋃₀ G)) (f : Fin k ↪ I) (w : I→Word) :
    ∃ u : I→Word,(∀ i,Refines (u i) (w i)) ∧ InOne G (u ∘ f) := by
  let old := w ∘ f
  obtain ⟨x,xO,B,hB,hx⟩ := dense.inter_open_nonempty (box old) (box_open _) (box_nonempty _)
  obtain ⟨new,ref,_,sub⟩ := box_refine (opened B hB) hx old xO
  let u := Function.extend f new w
  have eq (i : Fin k) : u (f i) = new i := f.injective.extend_apply new w i
  have forAll (i : I) : Refines (u i) (w i) := by
    by_cases hi : ∃ j,f j=i
    · obtain ⟨j,rfl⟩ := hi
      rw [eq]; exact ref j
    · rw [show u i=w i from Function.extend_apply' _ _ _ hi]
      exact ⟨le_rfl,Subset.rfl⟩
  refine ⟨u,forAll,B,hB,?_⟩
  rw [show u ∘ f=new from funext eq]
  exact sub

theorem finite_requirements {arity : ℕ→ℕ} (G : ∀ i,Set (Set (Fin (arity i)→D)))
    (opened : ∀ i B,B ∈ G i → IsOpen B) (dense : ∀ i,Dense (⋃₀ G i)) {n : ℕ}
    (r : Finset (Constraint arity n)) (w : Stage (n+1)) :
    ∃ u : Stage (n+1),(∀ i,Refines (u i) (w i)) ∧ ∀ a ∈ r,InOne (G a.1) (u ∘ a.2) := by
  induction r using Finset.induction_on generalizing w with
  | empty => exact ⟨w,fun _ => ⟨le_rfl,Subset.rfl⟩,by simp⟩
  | insert a r ha ih =>
    obtain ⟨v,hv,safe⟩ := one_requirement (G a.1) (opened _) (dense _) a.2 w
    obtain ⟨u,hu,ok⟩ := ih v
    refine ⟨u,fun i => refines_trans (hu i) (hv i),?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|br
    · exact inOne_mono (fun i => hu _) safe
    · exact ok _ br
end HypergraphFusion
