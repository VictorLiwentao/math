/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted for Lean 4.35 from TauCetiProject/TauCeti at
fe5e81a62d72e47efd485db35d0a5585ad7b7407 (TauCeti/GroupTheory/Coxeter).
Only the results needed for the mask comparison are included.
See lean/LICENSE-TauCeti for the license.
-/
module
public import SolvedProblems.KazhdanLusztigTauRankTwo
public import Mathlib.Data.Finsupp.Order
public import Mathlib.GroupTheory.Coxeter.Length

/-! The sign criterion of Geometric/Sign.lean. We obtain the two-letter
factor directly by stripping a maximal alternating suffix. This avoids a
dependency on a separate construction of parabolic Coxeter systems. -/
public section
namespace CoxeterSystem
variable {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

private theorem before_braid {w x : W} {i j : I} {k : ℕ}
    (hi : ¬cs.IsRightDescent w i)
    (hx : x * cs.wordProd (alternatingWord i j k) = w)
    (hl : cs.length x + k = cs.length w)
    (hk : 0 < k) (hm : k ≤ M i j ∨ M i j = 0) :
    k < M i j ∨ M i j = 0 := by
  by_contra! bad
  have he : M i j = k := by omega
  have hb := cs.prod_alternatingWord_eq_prod_alternatingWord_sub i j k (by omega)
  rw [show M i j * 2 - k = k by omega] at hb
  cases k with
  | zero => omega
  | succ n =>
    rw [hb,alternatingWord_succ,cs.wordProd_concat,←mul_assoc] at hx
    have heq := cs.not_isRightDescent_iff.mp hi
    rw [←hx,cs.simple_mul_simple_cancel_right,hx] at heq
    have hp := cs.length_wordProd_le (alternatingWord i j n)
    rw [length_alternatingWord] at hp
    have := cs.length_mul_le x (cs.wordProd (alternatingWord i j n))
    omega

private theorem alternating_suffix {w : W} {i j : I} (hi : ¬cs.IsRightDescent w i)
    (x : W) (k : ℕ) (hx : x * cs.wordProd (alternatingWord i j k) = w)
    (hl : cs.length x + k = cs.length w) (hk : 0 < k)
    (hm : k ≤ M i j ∨ M i j = 0)
    (ha : ¬cs.IsRightDescent x (if Even k then i else j)) :
    ∃ y n, cs.length y < cs.length w ∧ ¬cs.IsRightDescent y i ∧ ¬cs.IsRightDescent y j ∧
      (n < M i j ∨ M i j = 0) ∧ y * cs.wordProd (alternatingWord i j n) = w := by
  have hlt := cs.before_braid hi hx hl hk hm
  let s := if Even k then j else i
  by_cases hs : cs.IsRightDescent x s
  · have he := cs.isRightDescent_iff.mp hs
    have hn : ¬cs.IsRightDescent (x * cs.simple s) (if Even (k+1) then i else j) := by
      have ht : (if Even (k+1) then i else j) = s := by
        unfold s
        split <;> split <;> first | rfl | (simp only [Nat.even_iff] at *; omega)
      rw [ht]
      exact cs.isRightDescent_iff_not_isRightDescent_mul.mp hs
    exact alternating_suffix (j := j) hi (x * cs.simple s) (k+1) (by
      rw [alternatingWord_succ',cs.wordProd_cons,←mul_assoc]
      change x * cs.simple s * cs.simple s * _ = _
      rw [cs.simple_mul_simple_cancel_right,hx]) (by omega) (by omega) (by omega) hn
  · refine ⟨x,k,by omega,?_,?_,hlt,hx⟩ <;>
      by_cases e : Even k <;> simp [s,e] at ha hs <;> assumption
termination_by cs.length x
decreasing_by exact hs

private theorem geometricRepresentation_single_nonneg {w : W} {i : I}
    (h : ¬cs.IsRightDescent w i) : 0 ≤ cs.geometricRepresentation w (Finsupp.single i 1) := by
  induction w using (measure cs.length).wf.induction generalizing i with
  | h w ih =>
    by_cases he : w = 1
    · simp [he]
    obtain ⟨j,hj⟩ := cs.exists_rightDescent_of_ne_one he
    obtain ⟨y,n,hy,hi,hj',hn,hw⟩ := cs.alternating_suffix (j := j) h (w * cs.simple j) 1
      (by simp [alternatingWord,cs.simple_mul_simple_cancel_right])
      (cs.isRightDescent_iff.mp hj) (by decide) (by omega)
      (by simpa using cs.isRightDescent_iff_not_isRightDescent_mul.mp hj)
    obtain ⟨a,b,ha,hb,hab⟩ := cs.rankTwo_nonnegative i j hn
    rw [←hw,map_mul,Module.End.mul_apply,hab,map_add,map_smul,map_smul]
    exact add_nonneg (smul_nonneg ha (ih y hy hi)) (smul_nonneg hb (ih y hy hj'))

private theorem geometricRepresentation_single_pos {w : W} {i : I}
    (h : ¬cs.IsRightDescent w i) : 0 < cs.geometricRepresentation w (Finsupp.single i 1) :=
  lt_of_le_of_ne (cs.geometricRepresentation_single_nonneg h)
    ((map_ne_zero_iff _ (cs.geometricRepresentation.apply_bijective w).injective).mpr
      (Finsupp.single_ne_zero.mpr one_ne_zero)).symm

private theorem geometricRepresentation_single_neg {w : W} {i : I}
    (h : cs.IsRightDescent w i) : cs.geometricRepresentation w (Finsupp.single i 1) < 0 := by
  have hpos := cs.geometricRepresentation_single_pos
    (cs.isRightDescent_iff_not_isRightDescent_mul.mp h)
  rwa [cs.geometricRepresentation_mul_simple_single, neg_pos] at hpos

/-- **The geometric sign criterion, positive case.** The root `ρ(w) αᵢ` is positive exactly when `i`
is not a right descent of `w`, that is, when `ℓ(w sᵢ) = ℓ(w) + 1`. -/
theorem geometricRepresentation_single_pos_iff (w : W) (i : I) :
    0 < cs.geometricRepresentation w (Finsupp.single i 1) ↔ ¬cs.IsRightDescent w i :=
  ⟨fun hpos hd ↦ lt_asymm hpos (cs.geometricRepresentation_single_neg hd),
    cs.geometricRepresentation_single_pos⟩

/-- **The geometric sign criterion, negative case.** The root `ρ(w) αᵢ` is negative exactly when `i`
is a right descent of `w`, that is, when `ℓ(w sᵢ) + 1 = ℓ(w)`. -/
theorem geometricRepresentation_single_neg_iff (w : W) (i : I) :
    cs.geometricRepresentation w (Finsupp.single i 1) < 0 ↔ cs.IsRightDescent w i :=
  ⟨fun hneg ↦ by_contra fun hd ↦ lt_asymm hneg (cs.geometricRepresentation_single_pos hd),
    cs.geometricRepresentation_single_neg⟩

/-- **Tits' theorem**: the standard geometric representation of a Coxeter system is faithful. -/
theorem geometricRepresentation_injective : Function.Injective cs.geometricRepresentation := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ by_contra fun hw₁ ↦ ?_
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw₁
  have hneg := cs.geometricRepresentation_single_neg hi
  rw [hw, Module.End.one_apply] at hneg
  exact (Finsupp.single_nonneg.mpr zero_le_one).not_gt hneg
end CoxeterSystem
