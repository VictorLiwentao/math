module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The cofactor construction of §3, with the pivot columns indexed by J
and the remaining columns by P. Replacing a pivot in place instead of
appending and deleting absorbs the alternating sign, up to one global sign. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Matrix Module Submodule
variable {R J P K : Type*} [Field K] [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]
    (G : Matrix R (J ⊕ P) K) (rows : J → R)

def pivotMinor := G.submatrix rows Sum.inl

def relationVector (p : P) : J ⊕ P → K :=
  Sum.elim (-((pivotMinor G rows).cramer (fun j => G (rows j) (.inr p))))
    (Pi.single p (pivotMinor G rows).det)

omit [Fintype P] in
theorem relation_pivot (p : P) (j : J) :
    relationVector G rows p (.inl j) =
      -((pivotMinor G rows).updateCol j (fun i => G (rows i) (.inr p))).det := rfl

theorem relation_on_rows (p : P) :
    G.submatrix rows id *ᵥ relationVector G rows p = 0 := by
  ext i
  have h := congrFun (mulVec_cramer (pivotMinor G rows) (fun j => G (rows j) (.inr p))) i
  simp [mulVec,dotProduct,pivotMinor] at h
  simp [relationVector,mulVec,dotProduct,Fintype.sum_sum_type,Pi.single_apply,
    pivotMinor, h, mul_comm]

theorem relation_independent (hd : (pivotMinor G rows).det ≠ 0) :
    LinearIndependent K (relationVector G rows) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg p
  have h := congrFun hg (.inr p)
  simpa [Finset.sum_apply, relationVector,Pi.single_apply,mul_ite,hd] using h

omit [DecidableEq P] in
/-- Restricting to the rows of a maximal minor loses no equations. -/
theorem ker_restrict (hd : (pivotMinor G rows).det ≠ 0)
    (maximal : G.rank = Fintype.card J) :
    G.mulVecLin.ker = (G.submatrix rows id).mulVecLin.ker := by
  let A := G.submatrix rows id
  have hr : (pivotMinor G rows).rank = Fintype.card J := by
    rw [rank_eq_finrank_span_cols,finrank_span_eq_card (linearIndependent_cols_of_det_ne_zero hd)]
  have eq : A.rank = G.rank :=
    le_antisymm (G.rank_submatrix_le rows id) (by
      rw [maximal,←hr]
      exact A.rank_submatrix_le id Sum.inl)
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    ext i
    exact congrFun (show G *ᵥ x = 0 from hx) (rows i)
  · exact Nat.add_left_cancel (show G.rank + finrank K G.mulVecLin.ker =
        G.rank + finrank K A.mulVecLin.ker from
      G.mulVecLin.finrank_range_add_finrank_ker.trans
        (by rw [←eq]; exact A.mulVecLin.finrank_range_add_finrank_ker.symm))

theorem relation_span (hd : (pivotMinor G rows).det ≠ 0)
    (maximal : G.rank = Fintype.card J) :
    span K (Set.range (relationVector G rows)) = G.mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [ker_restrict G rows hd maximal]
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact relation_on_rows G rows p
  · rw [finrank_span_eq_card (relation_independent G rows hd)]
    have h : G.rank + finrank K G.mulVecLin.ker = finrank K (J ⊕ P → K) :=
      G.mulVecLin.finrank_range_add_finrank_ker
    rw [maximal, finrank_pi, Fintype.card_sum] at h
    exact (Nat.add_left_cancel h).symm
end KLMasks
