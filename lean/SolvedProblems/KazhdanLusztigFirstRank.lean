module
public import SolvedProblems.KazhdanLusztigRule
public import SolvedProblems.KazhdanLusztigSpecialization

/-! The uncolored first graph and the rank of an arbitrary largest
unbalanced minor. This connects the actual graph to the cofactor argument. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Matrix ZMod MvPolynomial Module Submodule
open scoped Classical

namespace Square
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} [NeZero L]
    (G : Square I Empty L)

def plain := Matrix.of fun i j => ∑ e : G.Edge i j, stdAddChar (G.phase i j e)

theorem plain_det : G.matrix.det = C G.plain.det := by
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [matrix,plain,map_sum,show ∀ c : Option Empty, exponent c = 0 from by
    rintro (_|e); · rfl
    exact e.elim,monomial_zero']

theorem plain_expansion (even : 2 ∣ L) :
    G.plain.det = ∑ m : G.Matching, stdAddChar (G.total m) := by
  apply C_injective Empty ℂ
  rw [← G.plain_det,G.determinant_expansion even,map_sum]
  have hz (m : G.Matching) : G.colors m = 0 := by
    ext i
    exact i.elim
  simp [hz,monomial_zero']

end Square

namespace Rule
open Moves
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

def firstMatrix (M : CoxeterMatrix S) (w : Fin n → S) : Matrix (Row w) (Slot w) ℂ :=
  Matrix.of fun r j => ∑ e : (graph M w).Edge r j, stdAddChar ((graph M w).phase r j e)

variable [LinearOrder (Slot w)]

theorem first_independent (T : Set (Slot w)) :
    (graph M w).Admissible T ↔ LinearIndepOn ℂ (firstMatrix M w).col T := by
  let := Fintype.ofFinite T
  let A := (firstMatrix M w).submatrix id (Subtype.val : T → Slot w)
  change (∃ f : T ↪ Row w, ((graph M w).minor T f).Unbalanced) ↔ LinearIndependent ℂ A.col
  rw [←full_minor_iff]
  refine exists_congr fun f => ?_
  rw [Square.unbalanced_iff_det_ne_zero _ (even M w), Square.plain_det,
    map_ne_zero_iff _ (C_injective Empty ℂ)]
  rfl

variable (g : Choice M w)
def splitSlots : (g.J ⊕ Color w g) ≃ Slot w := Equiv.sumCompl (· ∈ g.J)
def splitMatrix := (firstMatrix M w).submatrix id (splitSlots g)

theorem minor_ne :
    let := Fintype.ofFinite g.J
    (pivotMinor (splitMatrix g) g.rows).det ≠ 0 := by
  let := Fintype.ofFinite g.J
  have h := (Square.unbalanced_iff_det_ne_zero _ (even M w)).mp g.unbalanced
  rw [Square.plain_det,map_ne_zero_iff _ (C_injective Empty ℂ)] at h
  exact h

theorem split_rank :
    let := Fintype.ofFinite g.J
    let := Fintype.ofFinite (Color w g)
    (splitMatrix g).rank = Fintype.card g.J := by
  let := Fintype.ofFinite g.J
  let := Fintype.ofFinite (Color w g)
  apply le_antisymm
  · let v := (firstMatrix M w).col
    let T := pivots (⊥ : Submodule ℂ _) v
    let := Fintype.ofFinite T
    have h := g.maximal T ((first_independent T).mpr (pivots_independent _))
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
    apply le_trans ((firstMatrix M w).rank_submatrix_le id (splitSlots g))
    rw [rank_eq_finrank_span_cols]
    change finrank ℂ (span ℂ (Set.range v)) ≤ _
    rw [←pivots_span v,← Set.range_domRestrict]
    exact (finrank_span_eq_card (pivots_independent v)).le.trans h
  · have h := (splitMatrix g).rank_submatrix_le g.rows Sum.inl
    change (pivotMinor (splitMatrix g) g.rows).rank ≤ _ at h
    rw [rank_eq_finrank_span_cols, finrank_span_eq_card
      (linearIndependent_cols_of_det_ne_zero (minor_ne g))] at h
    exact h

end Rule
end KLMasks
