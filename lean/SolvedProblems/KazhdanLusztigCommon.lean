module
public import SolvedProblems.KazhdanLusztigIndependence
public import SolvedProblems.KazhdanLusztigRank

/-! One rational specialization for every minor test at every nonempty
mask grade, with an additional nonvanishing polynomial allowed. -/
@[expose] public section
noncomputable section
namespace KLMasks
open MvPolynomial Module Submodule
open scoped Classical
namespace Graph
variable {ι C : Type*} {L : ℕ} [NeZero L] {R I : ι → Type*}
  [Finite ι] [∀ i, Finite (R i)] [∀ i, Finite (I i)] [∀ i, LinearOrder (I i)]

theorem common_eval (G : (i : ι) → Graph (R i) (I i) C L) (even : 2 ∣ L)
    (extra : MvPolynomial C ℂ) (he : extra ≠ 0) :
    ∃ x : C → ℚ, eval (fun c => (x c : ℂ)) extra ≠ 0 ∧ ∀ i T,
      (G i).Admissible T ↔ LinearIndepOn ℂ ((G i).evaluated (fun c => (x c : ℂ))).col T := by
  let J := Σ i, Σ T : Set (I i), T ↪ R i
  let D (j : J) := ↥j.2.1
  let H (j : J) : Square (D j) C L := (G j.1).minor j.2.1 j.2.2
  let : ∀ j, Fintype (D j) := fun _ => Fintype.ofFinite _
  obtain ⟨x,hx,h⟩ := simultaneous_minors (I := D) even H extra he
  let y := fun c => (x c : ℂ)
  refine ⟨x,hx,fun i T => ?_⟩
  let := Fintype.ofFinite T
  let A := ((G i).evaluated y).submatrix id (Subtype.val : T → I i)
  change (∃ f : T ↪ R i, ((G i).minor T f).Unbalanced) ↔ LinearIndependent ℂ A.col
  rw [←full_minor_iff]
  refine exists_congr fun f => ?_
  have hm : (eval y).mapMatrix ((G i).minor T f).matrix = A.submatrix f id := by
    apply Matrix.ext
    intro a b
    simp [A,Square.matrix,minor,evaluated,map_sum]
    rfl
  rw [←hm]
  exact (h ⟨i,T,f⟩).symm

omit [NeZero L] [Finite ι] in
theorem selected_pivots {i : ι} (G : Graph (R i) (I i) C L) (v : I i → R i → ℂ)
    (hv : ∀ T, G.Admissible T ↔ LinearIndepOn ℂ v T) :
    G.Selected (pivots (⊥ : Submodule ℂ _) v) := by
  let B := pivots (⊥ : Submodule ℂ _) v
  let := Fintype.ofFinite B
  have hi : LinearIndepOn ℂ v B := pivots_independent _
  refine ⟨(hv _).mpr hi, fun T hT => ?_⟩
  have ht := (hv _).mp hT
  refine ⟨?_,fun _ i hit miss => pivots_lex_first v T ht i hit miss⟩
  let := Fintype.ofFinite T
  change Nat.card T ≤ Nat.card B
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←finrank_span_eq_card ht,
    ←finrank_span_eq_card hi]
  change finrank ℂ (span ℂ (Set.range (T.domRestrict v))) ≤
    finrank ℂ (span ℂ (Set.range (B.domRestrict v)))
  rw [Set.range_domRestrict,Set.range_domRestrict]
  rw [show v '' B = v '' pivots (⊥ : Submodule ℂ _) v from rfl, pivots_span]
  exact Submodule.finrank_mono (span_mono (Set.image_subset_range _ _))

end Graph

namespace Rule
open Moves
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S) [LinearOrder (Slot w)] (g : Choice M w)

/-- A single vector of rational colors realizes every selected basis
at once, with arbitrary additional nonvanishing constraint. -/
theorem common_pivots (extra : MvPolynomial (Color w g) ℂ) (he : extra ≠ 0) :
    ∃ x : Color w g → ℚ, eval (fun c => (x c : ℂ)) extra ≠ 0 ∧
      ∀ a : Mask n, let u := endpoint cs w a; let d := degree cs w a; (second cs w g u d).basisSet = pivots (⊥ : Submodule ℂ _)
          (slotEvaluation cs w u d (slotMap g (fun c => (x c : ℂ)))).col := by
  let G := fun a : Mask n => second cs w g (endpoint cs w a) (degree cs w a)
  obtain ⟨x,hx,h⟩ := Graph.common_eval G (even M w) extra he
  refine ⟨x,hx,fun a => ?_⟩
  dsimp only
  rw [← evaluated_second]
  exact (G a).unique ((G a).basis_selected (even M w))
    (Graph.selected_pivots (ι := Mask n) (R := fun a => Fiber cs w (endpoint cs w a))
      (I := fun a => Col cs w (endpoint cs w a) (degree cs w a)) (i := a) _ _ (h a))
end Rule
end KLMasks
