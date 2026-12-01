module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
namespace AffineCompact

/-- Each constraint applies a fixed relation to a finite tuple of variables.
The sets of variables and constraints may both be infinite. -/
structure Instance (C V B : Type*) where
  arity : C → ℕ
  varAt : (c : C) → Fin (arity c) → V
  relation : (c : C) → Set (Fin (arity c) → B)

namespace Instance
variable {C V B : Type*} (I : Instance C V B)

def holds (s : V → B) (c : C) : Prop := (fun i => s (I.varAt c i)) ∈ I.relation c

def solves (s : V → B) : Prop := ∀ c, I.holds s c

def FinSat : Prop := ∀ F : Finset C, ∃ s : V → B, ∀ c ∈ F, I.holds s c

def Invariant (G : Type*) [SMul G V] : Prop := ∀ (g : G) s, I.solves s → I.solves (fun v => s (g • v))

theorem closed_holds [TopologicalSpace B] [DiscreteTopology B] (c : C) :
    IsClosed {s : V → B | I.holds s c} :=
  (isClosed_discrete (I.relation c)).preimage (continuous_pi (fun i => continuous_apply (I.varAt c i)))

theorem closed_solutions [TopologicalSpace B] [DiscreteTopology B] :
    IsClosed {s : V → B | I.solves s} := by
  change IsClosed {s : V → B | ∀ c, I.holds s c}
  simpa only [Set.ofPred_forall] using isClosed_iInter I.closed_holds

/-- Compactness of a finite discrete product gives a ground solution of every
finitely satisfiable finitary instance. -/
theorem ground_solution [Finite B] (h : I.FinSat) : ∃ s, I.solves s := by
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  have finite (F : Finset C) : (⋂ c ∈ F, {s : V → B | I.holds s c}).Nonempty := by
    obtain ⟨s,hs⟩ := h F
    exact ⟨s,Set.mem_iInter.mpr (fun c => Set.mem_iInter.mpr (hs c))⟩
  obtain ⟨s,hs⟩ := CompactSpace.iInter_nonempty I.closed_holds finite
  exact ⟨s, Set.mem_iInter.mp hs⟩

end Instance
end AffineCompact
