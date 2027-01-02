import DMM.RelativeSpecial

/-! Special dimension on a regular geometric fiber, conditional on the
complex no-collision statement at its transported parameter. No family
spread-out or analytic assertion is part of this dimension calculation. -/
namespace DMM.Relative
open Set Function Specialize
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {t : K}

theorem dimension_of_nonspecial (ht : RegularFiber t)
    (h : ¬ Special ht.free (locus (onCurve t))) :
    IsLeast (specialDimensions ht.free) 2 := by
  refine ⟨surface_witness ht,?_⟩
  rintro d ⟨Y,sub,dim,sp⟩
  apply dimension_increases (curve_dimension ht) dim
  exact ⟨sub,fun le => h ((Set.Subset.antisymm le sub) ▸ sp)⟩

/-- Relative special dimension defined on the geometric generic fiber.
The same proof works for a regular closed fiber isomorphic to ℂ. -/
theorem special_dimension (e : K ≃+* ℂ) (ht : RegularFiber t)
    (H : ∀ {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b n : ℕ},
      1 < l → PresentedByForms G l → a < b → 0 < n →
      Function.Commute ((projectiveMap (e t) (Transport.baseFree e ht.free))^[n]) g →
      g^[a] '' locus (onCurve (e t)) ≠ g^[b] '' locus (onCurve (e t))) :
    IsLeast (specialDimensions ht.free) 2 :=
  dimension_of_nonspecial ht (nonspecial e ht.free H)
end
end DMM.Relative
