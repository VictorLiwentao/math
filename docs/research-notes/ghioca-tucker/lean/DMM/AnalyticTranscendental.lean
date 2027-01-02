import DMM.AnalyticPerfect

/-! Choose a nonharmonic point of the Green potential avoiding all
algebraic numbers over the coefficient field. -/
noncomputable section
namespace DMM
open Set InnerProductSpace

theorem conic_contact_transcendental (K : Type) [Field K] [Algebra K ℂ] [Countable K] :
    ∃ z : ℂ, Transcendental K z ∧ z ∈ closure (contacts (conicValue .W)) := by
  let : Countable (AddMonoidAlgebra K ℕ) := AddMonoidAlgebra.coeff_injective.countable
  let : Countable (Polynomial K) := Polynomial.toFinsupp_injective.countable
  let S := ⋃ p : Polynomial K, p.rootSet ℂ
  have hs : S.Countable := Set.countable_iUnion (fun p => (p.rootSet_finite ℂ).countable)
  obtain ⟨z,hz,hn⟩ := conic_contact_avoiding S hs
  refine ⟨z,?_,hn⟩
  rintro ⟨p,hp,h⟩
  exact hz (mem_iUnion.mpr ⟨p,Polynomial.mem_rootSet.mpr ⟨hp,h⟩⟩)

theorem conic_nonharmonic_transcendental (K : Type) [Field K] [Algebra K ℂ] [Countable K] :
    ∃ z : ℂ, Transcendental K z ∧ ¬ HarmonicAt (conicValue .W) z := by
  obtain ⟨z,hz,h⟩ := conic_contact_transcendental K
  have hm : closure (contacts (conicValue .W)) ⊆ {z | HarmonicAt (conicValue .W) z}ᶜ :=
    closure_minimal (fun _ hx => not_harmonic_contact hx)
      (isOpen_setOfPred_harmonicAt _).isClosed_compl
  exact ⟨z,hz,hm h⟩

end DMM
