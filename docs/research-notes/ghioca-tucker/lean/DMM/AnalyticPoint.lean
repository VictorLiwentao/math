import DMM.AnalyticIncidence

/-! The incidence equations have a solution in a finite extension of
the coefficient field, with no smoothness hypothesis on the equations. -/
noncomputable section
namespace DMM
open Set Function IntermediateField

lemma countable_adjoin_parameter (t : ℂ) : Countable ℚ⟮t⟯ := by
  let : Countable (AddMonoidAlgebra ℚ ℕ) := AddMonoidAlgebra.coeff_injective.countable
  let : Countable (Polynomial ℚ) := Polynomial.toFinsupp_injective.countable
  let f (a : Polynomial ℚ × Polynomial ℚ) : ℂ :=
    Polynomial.aeval t a.1 / Polynomial.aeval t a.2
  have h : ((ℚ⟮t⟯ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ range f := by
    intro x hx
    obtain ⟨a,b,e⟩ := (mem_adjoin_simple_iff ℚ x).mp hx
    exact ⟨(a,b),e.symm⟩
  exact ((countable_range f).mono h).to_subtype

set_option maxHeartbeats 1200000 in
theorem branch_finite_extension (E : Type) [Field E] [Algebra E ℂ] (t u : E) :
    ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧
      ∃ v : Fin 4 → L, v ≠ 0 ∧
        ∀ j, branchEquations (algebraMap E L t) (algebraMap E L u) v j = 0 := by
  let C := algebraicClosure E ℂ
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed E
  obtain ⟨v,hv,h⟩ := branchEquations_solution C (algebraMap E C t) (algebraMap E C u)
  let w (i : Fin 4) := (v i : ℂ)
  let L := adjoin E (range w)
  let v' (i : Fin 4) : L := ⟨w i,subset_adjoin E (range w) (mem_range_self _)⟩
  have hf : FiniteDimensional E L := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    exact mem_algebraicClosure_iff'.mp (v i).property
  refine ⟨L,hf,v',?_,?_⟩
  · intro e
    apply hv
    funext i
    have ev : (v' i : ℂ) = 0 := congrArg (fun a : L => (a : ℂ)) (congrFun e i)
    exact Subtype.ext ev
  · intro j
    apply (algebraMap L ℂ).injective
    rw [branchEquations_map, map_zero, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    have he := congrArg (algebraMap C ℂ) (h j)
    rw [branchEquations_map, map_zero, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply] at he
    exact he

end DMM
