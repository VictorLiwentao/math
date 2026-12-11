module
public import SolvedProblems.KazhdanLusztigFirstRank

/-! Evaluating the signed copies gives the coordinates of the relation
vectors. Varying the colors gives the entire kernel in original slot order. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
open Matrix ZMod Module Submodule Moves
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}
    [LinearOrder (Slot w)] (g : Choice M w)

def rel (p : Color w g) : g.J ⊕ Color w g → ℂ :=
  let := Fintype.ofFinite g.J
  relationVector (splitMatrix g) g.rows p

theorem copies_weight (p : Color w g) (h : Option g.J) :
    Paths.weight (copies w g p h) = rel g p (match h with
      | none => Sum.inr p
      | some j => Sum.inl j) := by
  let := Fintype.ofFinite g.J
  let A := replaced w g p h
  let b : Phase M w := if h.isSome then ↑(modulus M w / 2) else 0
  have he : Paths.weight (copies w g p h) = A.plain.det * stdAddChar b := by
    rw [A.plain_expansion (even M w),Finset.sum_mul]
    change ((((Finset.univ : Finset A.Matching).toList.map fun m => A.total m + b).map
      stdAddChar).sum) = _
    simp only [List.map_map, Function.comp_def, AddChar.map_add_eq_mul]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [he]
  cases h with
  | none =>
    simp only [b,Option.isSome_none,Bool.false_eq_true,ite_false,AddChar.map_zero_eq_one,mul_one]
    simp only [rel,relationVector,Sum.elim_inr,Pi.single_eq_same]
    congr 1
  | some j =>
    simp only [b,Option.isSome_some,ite_true,half_turn (even M w),mul_neg_one]
    unfold rel
    rw [relation_pivot]
    congr 2
    apply Matrix.ext
    intro i k
    change firstMatrix M w (g.rows i) (if some j = some k then p.val else k.val) = _
    by_cases h : k = j
    · subst k
      simp [Matrix.updateCol,splitMatrix,splitSlots]
    · simp [Matrix.updateCol,h,Ne.symm h,pivotMinor,splitMatrix,splitSlots]

def slotMap (x : Color w g → ℂ) : Slot w → ℂ :=
  let := Fintype.ofFinite (Color w g)
  (∑ p, x p • rel g p) ∘ (splitSlots g).symm

theorem slot_range :
    Set.range (slotMap g) = (firstMatrix M w).mulVecLin.ker := by
  let := Fintype.ofFinite g.J
  let := Fintype.ofFinite (Color w g)
  have hr : span ℂ (Set.range (rel g)) = (splitMatrix g).mulVecLin.ker :=
    relation_span _ _ (minor_ne g) (split_rank g)
  ext y
  have he : (firstMatrix M w).mulVecLin y = (splitMatrix g).mulVecLin (y ∘ splitSlots g) := by
    ext i
    exact ((splitSlots g).sum_comp (fun j => firstMatrix M w i j * y j)).symm
  rw [SetLike.mem_coe,LinearMap.mem_ker,he,← LinearMap.mem_ker,← hr,mem_span_range_iff_exists_fun]
  refine exists_congr fun x => ?_
  change (∑ p, x p • rel g p) ∘ (splitSlots g).symm = y ↔ _
  constructor
  · intro h
    rw [←h]
    ext j
    simp
  · intro h
    rw [h]
    ext j
    simp

end KLMasks.Rule
