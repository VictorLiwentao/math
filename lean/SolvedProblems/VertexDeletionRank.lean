module

public import SolvedProblems.DeckDimension
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace DeckKernel
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Evaluation against the degree vector of the card with vertex `j` deleted. -/
def cardForm (j : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x, cardEntry G x j • (LinearMap.proj x : (V → ℝ) →ₗ[ℝ] ℝ)

/-- Common orthogonal complement of every degree-weighted deleted card. -/
def cardSpace : Submodule ℝ (V → ℝ) := ⨅ j, (cardForm G j).ker

theorem cardSpace_eq (hn : 2 < Fintype.card V) : cardSpace G = altSpace G := by
  apply SetLike.ext
  intro f
  calc
    f ∈ cardSpace G ↔ ∀ j, test G f j = 0 := by
      simp only [cardSpace, Submodule.mem_iInf, LinearMap.mem_ker, cardForm,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, test]
    _ ↔ f ∈ altSpace G := (kernel_signless G hn f).trans (edge_kernel G f)

/-- Each bipartite connected component contributes exactly one free real
mode, including isolated vertices. All other components contribute zero. -/
theorem dimension (hn : 2 < Fintype.card V) :
    Module.finrank ℝ (cardSpace G) = Nat.card (BipComp G) := by
  classical
  rw [cardSpace_eq G hn]
  let eq := LinearEquiv.ofBijective (coordinates G) (coordinates_bijective G)
  let _ := Fintype.ofFinite (BipComp G)
  rw [eq.finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

/-- A graph with no bipartite component has no unit vector satisfying
all the full-deck constraints. -/
theorem no_unit (hn : 2 < Fintype.card V) (nb : ∀ C, ¬Bip G C) :
    ¬ ∃ f : V → ℝ, (∀ j, test G f j = 0) ∧ ∑ j, (f j)^2 = 1 := by
  rintro ⟨f,h,unit⟩
  have alt : f ∈ altSpace G := (edge_kernel G f).mp ((kernel_signless G hn f).mp h)
  have zero (v : V) : f v = 0 :=
    vanishes G ⟨f,alt⟩ (G.connectedComponentMk v) (nb _) ⟨v,rfl⟩
  simp [zero] at unit

end
end DeckKernel
