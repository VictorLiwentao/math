module
public import SolvedProblems.KazhdanLusztigMinimum
public import SolvedProblems.KazhdanLusztigDistinct

/-! Reduction of the full mask identity to a statement about the graded commutant, without graph inputs. -/
@[expose] public section
noncomputable section
namespace KLMasks.Character
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W)

open Moves

/-- The remaining representation-theoretic obligation in the graph model.
It involves no first minors, ordering, color choices or selected masks.
The rank indexing here is the one in the manuscript's stalk formula. -/
def BottomCharacter : Prop :=
  ∀ {n : ℕ} (w : Fin n → S), cs.IsReduced (letters w) →
    ∃ p : Module.End ℂ (Free w), BottomSummand M p ∧ ScalarTop M p ∧
      ∀ u ∈ subwords cs (letters w), ∀ d,
        (stalkRank cs w p.ker u d : ℤ) = coefficient cs u (cs.wordProd (letters w)) d

theorem of_bottom_character (h : BottomCharacter cs) : MaskIdentity cs := by
  intro n w u word hr hu order g d
  obtain ⟨p,hp,hs,hc⟩ := h w hr
  exact (projected_count cs g hp.preserves hp.bottom hp.idem hs u d).trans (hc u hu d)

/-- A necessary and sufficient condition stated solely in terms of
commuting operators. No scalar endomorphism assumption is used here. -/
theorem mask_iff_minimum :
    MaskIdentity cs ↔
    ∀ {n : ℕ} (w : Fin n → S) (u : W), cs.IsReduced (letters w) →
      u ∈ subwords cs (letters w) → ∀ d,
      IsLeast {r : ℤ | ∃ T : Module.End ℂ (Free w), Preserves M T ∧
        T (atom (unitState w)) = 0 ∧ (residue cs w u d T : ℤ) = r}
        (coefficient cs u (cs.wordProd (letters w)) d) := by
  constructor
  · intro h n w u hr hu d
    let e := Fintype.equivFin (Slot w)
    let := LinearOrder.lift' e e.injective
    obtain ⟨g⟩ := Rule.has_choice M w
    rw [←h w u hr hu _ g d]
    exact minimum_residue cs w g u d
  intro h n w u word hr hu order g d
  exact (minimum_residue cs w g u d).unique (h w u hr hu d)

end KLMasks.Character
