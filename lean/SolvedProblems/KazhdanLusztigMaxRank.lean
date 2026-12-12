module
public import SolvedProblems.KazhdanLusztigRankComparison

/-! Generic specialization maximizes every prefix rank. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule Module Graph

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem rank_map_quot (A P : Submodule ℂ E) (h : P ≤ A) :
    finrank ℂ (A.map P.mkQ) + finrank ℂ P = finrank ℂ A := by
  have e := (P.mkQ.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype,LinearMap.ker_comp,ker_mkQ,
    ←finrank_map_subtype_eq,map_comap_subtype,inf_eq_right.mpr h] at e
  exact e

theorem maximal_rank {I : Type*} [Finite I] (v z : I → E)
    (h : ∀ s, LinearIndepOn ℂ v s → LinearIndepOn ℂ z s) (t : Set I) :
    finrank ℂ (span ℂ (v '' t)) ≤ finrank ℂ (span ℂ (z '' t)) := by
  have h₀ : LinearIndepOn ℂ v ∅ := by simp
  obtain ⟨b,hb,_,hs,hi⟩ := exists_linearIndepOn_extension h₀ (Set.empty_subset t)
  let := Fintype.ofFinite b
  have he : finrank ℂ (span ℂ (v '' b)) = finrank ℂ (span ℂ (z '' b)) := by
    rw [←Set.range_domRestrict,←Set.range_domRestrict]
    exact (finrank_span_eq_card hi).trans (finrank_span_eq_card (h b hi)).symm
  exact (finrank_mono (span_le.mpr hs)).trans
    (he.le.trans (finrank_mono (span_mono (Set.image_mono hb))))

end

variable [LinearOrder (Slot w)] (g : Choice M w)
    (u : W) (d : ℕ)

theorem one_generic :
    ∃ x : Color w g → ℂ, ∀ s, (second cs w g u d).Admissible s ↔
      LinearIndepOn ℂ ((second cs w g u d).evaluated x).col s := by
  obtain ⟨x,_,h⟩ := Graph.common_eval (ι := Unit) (R := fun _ => Fiber cs w u)
    (I := fun _ => Col cs w u d) (fun _ => second cs w g u d) (even M w) 1 one_ne_zero
  exact ⟨_,h ()⟩

theorem regular_basis {x : Color w g → ℂ} (h : ∀ s,
    (second cs w g u d).Admissible s ↔ LinearIndepOn ℂ ((second cs w g u d).evaluated x).col s) :
    BasisAt cs w g (slotMap g x) u d := by
  have he := Graph.selected_pivots (ι := Unit) (R := fun _ => Fiber cs w u)
    (I := fun _ => Col cs w u d) (i := ()) _ _ h
  have hb := (second cs w g u d).unique ((second cs w g u d).basis_selected (even M w)) he
  unfold BasisAt
  rw [hb,evaluated_second]
  exact quotient_pivots _ _ (bare_suffix cs w u d)

theorem before_max {x : Color w g → ℂ} (h : ∀ s,
    (second cs w g u d).Admissible s ↔ LinearIndepOn ℂ ((second cs w g u d).evaluated x).col s)
    (z : Color w g → ℂ) :
    finrank ℂ (beforeBare cs w u d (operator (slotMap g z))) ≤
      finrank ℂ (beforeBare cs w u d (operator (slotMap g x))) := by
  unfold beforeBare
  rw [←evaluated_blocks cs w g z,←evaluated_blocks cs w g x]
  apply maximal_rank
  intro s hs
  apply (h s).mp
  rw [admissible_eval _ (even M w)]
  let := Fintype.ofFinite s
  let A := ((second cs w g u d).evaluated z).submatrix id (Subtype.val : s → Col cs w u d)
  obtain ⟨f,hf⟩ := (full_minor_iff A).mpr hs
  exact ⟨z,f,hf⟩

omit [LinearOrder (Slot w)] in
theorem before_le {T : Module.End ℂ (Free w)} (ht : Preserves M T) :
    beforeBare cs w u d T ≤ filtration cs w u (d+1) := by
  rw [before_eq cs w u d ht]
  apply sup_le
  · exact span_mono (Set.image_mono (fun _ h => Nat.lt_succ_of_lt h))
  rintro _ ⟨x,hx,rfl⟩
  exact induced_filtered cs u ht hx

end KLMasks.Moves
