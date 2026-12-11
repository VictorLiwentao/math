module
public import SolvedProblems.KazhdanLusztigCommon
public import SolvedProblems.KazhdanLusztigBruhat

/-! The actual two-graph selection in grade zero. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
open Moves Character Submodule
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S)

theorem empty_descents (a : Mask n) (h : degree cs w a = 0) :
    descents cs w a = (fun _ => false) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [degree] at h
    rw [descents, ih _ _ (Nat.add_eq_zero_iff.mp h).1]
    funext i
    cases i using Fin.cases with
    | zero => cases e : lastDown cs w a <;> simp [e] at h ⊢
    | succ i => simp

theorem empty_families {L : ℕ} [NeZero L] (jump : S → S → ZMod L) (a f : Mask n)
    (h : degree cs w a = 0) : Paths.families cs jump w a f = [0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degree] at h
    rw [Paths.families]
    cases e : lastDown cs w a
    · simpa only [e, Bool.false_eq_true, ite_false] using ih _ _ (f ∘ Fin.succ)
        (Nat.add_eq_zero_iff.mp h).1
    · simp [e] at h

theorem empty_route (a f : Mask n) (j : Slot w) (h : degree cs w a = 0) :
    routeFactor cs w a f j = 0 := by
  unfold routeFactor
  apply ite_eq_right
  intro e
  have hpos := j.property.1
  rw [e,empty_descents cs w a h] at hpos
  simp [occupied] at hpos

variable [LinearOrder (Slot w)] (g : Choice M w) (u : W)

theorem no_down_chosen (a : Mask n) (he : endpoint cs w a = u) (ha : degree cs w a = 0) :
    Chosen cs w g u 0 a := by
  obtain ⟨t,_,ht⟩ := common_pivots cs w g 1 one_ne_zero
  specialize ht a
  dsimp only at ht
  rw [he,ha] at ht
  let z := slotMap g (fun c => (t c : ℂ))
  let v := (slotEvaluation cs w u 0 z).col
  let x : Col cs w u 0 := ⟨2,a,he,by simp [ha]⟩
  refine ⟨_,(second cs w g u 0).basis_selected (even M w),x,?_,rfl,rfl⟩
  rw [ht]
  have earlier : span ℂ (v '' Set.Iio x) ≤ ⊥ := by
    refine span_le.mpr ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨i,b,hb,hg⟩ := y
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hg
    rw [ite_eq_right hi] at hg
    have e := no_down_unique cs w (hb.trans he.symm) hg ha
    subst b
    have hne : i ≠ 2 := by
      rintro rfl
      exact lt_irrefl x hy
    have : i = 1 := by omega
    subst i
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    funext f
    simp [v, Matrix.col,slotEvaluation,empty_route cs w a _ _ ha]
  change v x ∉ (⊥ : Submodule ℂ _) ⊔ span ℂ (v '' Set.Iio x)
  rw [le_bot_iff.mp earlier, sup_bot_eq, Submodule.mem_bot]
  intro bad
  have h := congrFun bad (⟨a,he⟩ : Fiber cs w u)
  simp [v, x, Matrix.col, slotEvaluation, empty_families cs w _ a a ha, Paths.weight] at h

theorem constant_one_of_mem (hw : cs.IsReduced (letters w)) (hu : u ∈ subwords cs (letters w)) :
    (maskPolynomial cs w g u).coeff 0 = 1 := by
  obtain ⟨a,he,ha⟩ := no_down_exists cs w hw u ((mem_iff_bruhat cs hw u).mp hu)
  let _ : Unique {b // Chosen cs w g u 0 b} :=
    { default := ⟨a,no_down_chosen cs w g u a he ha⟩
      uniq := fun b => by
        obtain ⟨e,h⟩ := chosen_grade cs w g u 0 _ b.property
        exact Subtype.ext (no_down_unique cs w (e.trans he.symm) h ha) }
  rw [count_masks,Nat.card_unique, Nat.cast_one]

end KLMasks.Rule
