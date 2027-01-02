import DMM.RelativeCones
import DMM.RegularPrimeHeight

/-! For a nonempty irreducible projective set, the dimension convention
is height of the homogeneous vanishing ideal plus dimension equals three.
A strict irreducible enlargement of the curve has dimension at least two. -/
namespace DMM.Relative
open Set Function MvPolynomial Specialize
noncomputable section
variable {K : Type*} [Field K] {t : K}

def IntegralOfDimension (Y : Set (P3 K)) (d : ℕ) : Prop :=
  ClosedByForms Y ∧ (coneIdeal Y).IsPrime ∧ (coneIdeal Y).height + (d : ℕ∞) = 3

lemma strict_height {V Y : Set (P3 K)} (hv : ClosedByForms V)
    (pv : (coneIdeal V).IsPrime) (py : (coneIdeal Y).IsPrime) (sub : V ⊂ Y) :
    (coneIdeal Y).height + 1 ≤ (coneIdeal V).height := by
  apply Ideal.height_add_one_le_of_lt_of_isPrime
  refine lt_of_le_not_ge ?_ ?_
  · intro h hh
    apply mem_vanishingIdeal_iff.mpr
    rintro x ⟨hx,hm⟩
    exact mem_vanishingIdeal_iff.mp hh _ ⟨hx,sub.1 hm⟩
  · intro le
    apply sub.2
    rw [closed_coneIdeal hv]
    intro p hp x hx e h hh
    exact mem_vanishingIdeal_iff.mp (le hh) _ ⟨hx,e.symm ▸ hp⟩

lemma dimension_increases {V Y : Set (P3 K)} {d : ℕ}
    (hv : IntegralOfDimension V 1) (hy : IntegralOfDimension Y d) (sub : V ⊂ Y) :
    2 ≤ d := by
  obtain ⟨closed,prime,h₁⟩ := hv
  obtain ⟨_,py,h₂⟩ := hy
  have lt := strict_height closed prime py sub
  by_contra bad
  have low : (d : ℕ∞) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
  have e : (3 : ℕ∞) ≤ (coneIdeal V).height := h₂.ge.trans
    ((add_le_add_right low _).trans lt)
  have absurd := (add_le_add_left e 1).trans (show (coneIdeal V).height + 1 ≤ 3 by
    simpa using h₁.le)
  norm_num at absurd

variable [IsAlgClosed K]

lemma curve_height (ht : RegularFiber t) : (coneIdeal (locus (onCurve t))).height = 2 := by
  classical
  rw [(curve_ideal ht).2]
  let S : Finset (Four K) := {fz (indets K),B (C t) (indets K)}
  let J : Ideal (Four K) := Ideal.span {fz (indets K),B (C t) (indets K)}
  change J.height = 2
  apply le_antisymm
  · have e : J = Ideal.span (S : Set (Four K)) := by simp [S,J]
    have minimal : J ∈ (Ideal.span (S : Set (Four K))).minimalPrimes :=
      ⟨⟨ht.curve,e.ge⟩,fun _ h _ => e.le.trans h.2⟩
    have hs : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset minimal).trans
      (by exact_mod_cast hs)
  · obtain ⟨v,hv,h,_⟩ := curve_meets_tangent t 0
    apply rank_height (ht.curve_rank v hv h) ht.curve
      (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    intro p hp
    change eval v p = 0
    rw [← aeval_eq_eval]
    have sub : p ∈ coneIdeal (locus (onCurve t)) := by rwa [(curve_ideal ht).2]
    exact mem_vanishingIdeal_iff.mp sub _ ((cone_curve t v).mpr ⟨hv,h⟩)

theorem curve_dimension (ht : RegularFiber t) : IntegralOfDimension (locus (onCurve t)) 1 := by
  refine ⟨(curve_ideal ht).1,?_,?_⟩
  · rw [(curve_ideal ht).2]
    exact ht.curve
  · rw [curve_height ht]
    norm_num

theorem surface_dimension (ht : RegularFiber t) : IntegralOfDimension (residualSurface t) 2 := by
  obtain ⟨h,e⟩ := surface_ideal ht
  refine ⟨h,?_,?_⟩
  · rw [e]
    exact (Ideal.span_singleton_prime ht.octic.ne_zero).mpr ht.octic
  · rw [e,Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ht.octic.ne_zero) ht.octic.not_isUnit]
    norm_num
end
end DMM.Relative
