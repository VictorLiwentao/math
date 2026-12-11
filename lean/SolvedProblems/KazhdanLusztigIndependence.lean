module
public import SolvedProblems.KazhdanLusztigRouting

/-! The order independence assertion of Theorem 1. Both the order on
slots and the choice of first minor may change. The second graph retains
its prescribed column order. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
open Moves
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S) {o₁ o₂ : LinearOrder (Slot w)}
    (g₁ : @Choice S M n w o₁) (g₂ : @Choice S M n w o₂)

theorem selected_independent (u : W) (d : ℕ) (T : Set (Col cs w u d)) :
    (@second S W _ M cs n w o₁ g₁ u d).Selected T ↔
    (@second S W _ M cs n w o₂ g₂ u d).Selected T := by
  apply Graph.selected_transfer _ _ (even M w)
  rw [@range_second S W _ M cs n w o₁ g₁ u d, @range_second S W _ M cs n w o₂ g₂ u d]

/-- The set of individual masks is unchanged, including when distinct
first minors have different pivot columns and thus different color types. -/
theorem chosen_independent (u : W) (d : ℕ) (a : Mask n) :
    @Chosen S W _ M cs n w o₁ g₁ u d a ↔ @Chosen S W _ M cs n w o₂ g₂ u d a := by
  unfold Chosen
  simp only [selected_independent cs w g₁ g₂]

theorem polynomial_independent (u : W) :
    @maskPolynomial S W _ M cs n w o₁ g₁ u = @maskPolynomial S W _ M cs n w o₂ g₂ u := by
  unfold maskPolynomial
  apply Finset.sum_congr rfl
  intro a _
  have he := chosen_independent cs w g₁ g₂ u (degree cs w a) a
  by_cases h : @Chosen S W _ M cs n w o₁ g₁ u (degree cs w a) a
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h,ite_eq_right (he.not.mp h)]

end KLMasks.Rule
