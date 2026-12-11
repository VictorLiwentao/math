module
public import SolvedProblems.KazhdanLusztigCommon

/-! A common map and bases over ℂ, before the open identification
of these quotients with the reduced stalks of the indecomposable. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Module Submodule Graph

theorem quotient_pivots {I J V : Type*} [LinearOrder I] [LinearOrder J]
    [Finite J] [AddCommGroup V] [Module ℂ V] (v : I → V) (b : J ↪o I)
    (suffix : ∀ i, i ∈ preceding b ∨ i ∈ Set.range b) :
    let P := span ℂ (v '' preceding b)
    let y := P.mkQ ∘ v ∘ b
    let T := b ⁻¹' pivots (⊥ : Submodule ℂ _) v
    LinearIndepOn ℂ y T ∧ span ℂ (y '' T) = span ℂ (Set.range y) := by
  intro P y T
  have ht : T = pivots P (v ∘ b) := by
    ext j
    have part : Set.Iio (b j) = preceding b ∪ b '' Set.Iio j := by
      ext i
      constructor
      · intro hi
        rcases suffix i with h|⟨k,rfl⟩
        · exact .inl h
        · exact .inr ⟨k,b.lt_iff_lt.mp hi,rfl⟩
      · rintro (h|⟨k,hk,rfl⟩)
        · exact h j
        · exact b.lt_iff_lt.mpr hk
    simp only [T,P,Set.mem_preimage,pivots,Set.mem_ofPred_eq,bot_sup_eq,
      part,Set.image_union,Submodule.span_union,Function.comp_apply]
    rw [Set.image_image]
  have he : T = pivots (⊥ : Submodule ℂ _) y := by
    rw [ht,show y = P.mkQ ∘ v ∘ b from rfl,←pivots_project,ker_mkQ]
  rw [he]
  exact ⟨pivots_independent _,pivots_span _⟩

namespace Rule
open Moves MvPolynomial
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S) [LinearOrder (Slot w)] (g : Choice M w)

def BasisAt (z : Slot w → ℂ) (u : W) (d : ℕ) : Prop :=
  let v := (slotEvaluation cs w u d z).col
  let b := bareBlock cs w u d
  let P := span ℂ (v '' preceding b)
  let y := P.mkQ ∘ v ∘ b
  let T := b ⁻¹' (second cs w g u d).basisSet
  LinearIndepOn ℂ y T ∧ span ℂ (y '' T) = span ℂ (Set.range y)

theorem common_bases (extra : MvPolynomial (Color w g) ℂ) (he : extra ≠ 0) :
    ∃ x : Color w g → ℚ, eval (fun c => (x c : ℂ)) extra ≠ 0 ∧
      let z := slotMap g (fun c => (x c : ℂ))
      z ∈ (firstMatrix M w).mulVecLin.ker ∧
        ∀ u d, BasisAt cs w g z u d := by
  obtain ⟨x,hx,h⟩ := common_pivots cs w g extra he
  let z := slotMap g (fun c => (x c : ℂ))
  refine ⟨x,hx,?_,fun u d => ?_⟩
  · change z ∈ (↑(firstMatrix M w).mulVecLin.ker : Set _)
    rw [← slot_range g]
    exact ⟨_,rfl⟩
  · by_cases ha : ∃ a : Mask n, endpoint cs w a = u ∧ degree cs w a = d
    · obtain ⟨a,rfl,rfl⟩ := ha
      have hm := h a
      dsimp only at hm
      unfold BasisAt
      rw [hm]
      exact quotient_pivots _ _ (bare_suffix cs w _ _)
    · have hI : IsEmpty {i : Col cs w u d // i.block = 2} :=
        ⟨fun i => ha ⟨i.val.mask,i.val.ends,by simpa [i.property] using i.val.grade⟩⟩
      simp [BasisAt,Set.eq_empty_of_isEmpty,Set.range_eq_empty]

end Rule
end KLMasks
