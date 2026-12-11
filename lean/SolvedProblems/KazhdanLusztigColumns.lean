module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! Column selection in the second graph. All of the lower and routed
columns precede the bare columns. Only their combined span matters. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Submodule Module Set
variable {K V U I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [LinearOrder I] [Finite I]

/-- P is the span of the blocks already processed. A column is marked
precisely when it adds a direction after all previous columns. -/
def pivots (P : Submodule K V) (v : I → V) : Set I :=
  {i | v i ∉ P ⊔ span K (v '' Iio i)}

theorem span_initial (P : Submodule K V) (v : I → V) (i : I) :
    v i ∈ P ⊔ span K (v '' (pivots P v ∩ Iic i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i ∈ pivots P v
    · exact (le_sup_right : span K _ ≤ P ⊔ _) (subset_span ⟨i,⟨hi,le_rfl⟩,rfl⟩)
    have h : v i ∈ P ⊔ span K (v '' Iio i) := not_not.mp hi
    suffices sub : span K (v '' Iio i) ≤ P ⊔ span K (v '' (pivots P v ∩ Iic i)) from
      (show P ⊔ span K (v '' Iio i) ≤ P ⊔ span K (v '' (pivots P v ∩ Iic i)) from
        sup_le le_sup_left sub) h
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (sup_le_sup_left (span_mono (image_mono (inter_subset_inter_right _
      (Iic_subset_Iic.mpr (le_of_lt hj))))) P) (ih j hj)

theorem pivots_independent (v : I → V) :
    LinearIndepOn K v (pivots (⊥ : Submodule K V) v) := by
  classical
  let S := pivots (⊥ : Submodule K V) v
  let := Fintype.ofFinite S
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra hi
  let t := Finset.univ.filter (fun j : S => g j ≠ 0)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  let a := t.max' ht
  have ha : g a ≠ 0 := (Finset.mem_filter.mp (t.max'_mem ht)).2
  have ha' : v a ∉ span K (v '' Iio a.val) := by
    simpa only [S,pivots, Set.mem_ofPred_eq,bot_sup_eq] using a.property
  apply ha'
  apply (Submodule.smul_mem_iff _ ha).mp
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hg
  rw [show g a • v a.val = _ from eq_neg_of_add_eq_zero_right hg]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ fun j hj => ?_
  by_cases hz : g j = 0
  · simp [hz]
  have hjt : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  have lt : j < a := lt_of_le_of_ne (Finset.le_max' _ _ hjt) (Finset.mem_erase.mp hj).1
  exact Submodule.smul_mem _ _ (subset_span ⟨j.val,lt,rfl⟩)

/-- At the first difference with any independent competitor, the pivot list
includes the earlier index. This characterizes the lexicographically first basis. -/
theorem pivots_lex_first (v : I → V) (T : Set I) (hT : LinearIndepOn K v T)
    (i : I) (hi : i ∈ T) (miss : i ∉ pivots (⊥ : Submodule K V) v) :
    ∃ j < i, j ∈ pivots (⊥ : Submodule K V) v ∧ j ∉ T := by
  by_contra! h
  apply hT.notMem_span hi
  have hx := span_initial (⊥ : Submodule K V) v i
  rw [bot_sup_eq] at hx
  refine span_mono (Set.image_mono ?_) hx
  rintro j ⟨hj,le⟩
  have ne : j ≠ i := fun e => miss (e ▸ hj)
  exact ⟨h j (lt_of_le_of_ne le ne) hj,ne⟩

omit [Finite I] in
theorem pivots_project (π : V →ₗ[K] U) (v : I → V) :
    pivots (LinearMap.ker π) v = pivots (⊥ : Submodule K U) (π ∘ v) := by
  ext i
  simp only [pivots,mem_ofPred_eq,bot_sup_eq,Set.image_comp,←LinearMap.map_span]
  apply not_congr
  rw [mem_sup,mem_map]
  constructor
  · rintro ⟨z,hz,y,hy,e⟩
    exact ⟨y,hy,by rw [Function.comp_apply,←e,map_add,LinearMap.mem_ker.mp hz,zero_add]⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨v i - y,LinearMap.sub_mem_ker_iff.mpr e.symm,y,hy,sub_add_cancel _ _⟩

theorem pivots_span (v : I → V) :
    span K (v '' pivots (⊥ : Submodule K V) v) = span K (range v) := by
  refine le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  have h := span_initial (⊥ : Submodule K V) v i
  rw [bot_sup_eq] at h
  exact span_mono (image_mono inter_subset_left) h

/-- After quotienting by the span of the lower and routed columns the
selected bare columns are an actual basis of the target space. -/
def projectedBasis (π : V →ₗ[K] U) (v : I → V)
    (h : span K (range (π ∘ v)) = ⊤) :
    Basis (pivots (LinearMap.ker π) v) K U :=
  Basis.mk (show LinearIndepOn K (π ∘ v) (pivots (LinearMap.ker π) v) by
    rw [pivots_project]; exact pivots_independent _)
    (by
      change ⊤ ≤ span K (range ((pivots (LinearMap.ker π) v).domRestrict (π ∘ v)))
      rw [Set.range_domRestrict,pivots_project,pivots_span,h])

theorem pivot_count (π : V →ₗ[K] U) (v : I → V)
    (h : span K (range (π ∘ v)) = ⊤) :
    Nat.card (pivots (LinearMap.ker π) v) = finrank K U := by
  let := Fintype.ofFinite (pivots (LinearMap.ker π) v)
  rw [Nat.card_eq_fintype_card,finrank_eq_card_basis (projectedBasis π v h)]

/-- A column list has full rank exactly when some choice of distinct
rows gives a nonsingular square. This also covers an empty list. -/
theorem full_minor_iff {R J : Type*} [Finite R] [Fintype J] [DecidableEq J]
    (A : Matrix R J K) :
    (∃ f : J ↪ R, (A.submatrix f id).det ≠ 0) ↔ LinearIndependent K A.col := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    have hi := Matrix.linearIndependent_cols_of_det_ne_zero hf
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    apply Fintype.linearIndependent_iff.mp hi g
    ext i
    simpa [Finset.sum_apply,Matrix.col] using congrFun h (f i)
  · intro h
    obtain ⟨ι,r,inj,sp,ind⟩ := exists_linearIndependent' K A.row
    let := Fintype.ofFinite R
    let := Fintype.ofInjective r inj
    have hc : Fintype.card J = Fintype.card ι := by
      rw [←finrank_span_eq_card h,←finrank_span_eq_card ind,sp,
        ←Matrix.rank_eq_finrank_span_cols,←Matrix.rank_eq_finrank_span_row]
    let e := Fintype.equivOfCardEq hc
    refine ⟨⟨r ∘ e,inj.comp e.injective⟩,Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_row ?_)⟩
    exact ind.comp e e.injective

end KLMasks
