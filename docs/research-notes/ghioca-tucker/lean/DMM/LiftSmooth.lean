import DMM.LiftResidue

/-! The square-zero infinitesimal lifting criterion on each standard
affine chart of the projective family. The coefficient parameter stays
fixed, even when the test algebra contains nilpotents. -/
noncomputable section
namespace DMM.Lift
open MvPolynomial DMM.Specialize
universe u
variable {R : Type u} [CommRing R]

lemma scale {f : Z} {d : ℕ} (h : f.IsHomogeneous d) (x : Vec R) (c : R) :
    aeval (c • x) f = c^d * aeval x f := by
  classical
  rw [f.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [aeval_monomial,aeval_monomial,h.degree_eq_sum_deg_support ha]
  simp only [Pi.smul_apply,smul_eq_mul,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

lemma scale_value (x : Vec R) (c t : R) : value (c • x) t = c^8 * value x t := by
  rw [value,value,scale B0_hom,scale shiftB_hom]
  ring

/-- A solution modulo any square-zero ideal on any normalized chart
lifts to a solution in the same chart. A tuple of lifts of residue
coordinates can always be chosen with the pivot equal to one. -/
def Lifts (f : Z) (s : R) : Prop :=
  ∀ I : Ideal R, I^2 = ⊥ → ∀ k : Fin 4, ∀ x : Vec R, x k = 1 →
    aeval x f ∈ I → value x s ∈ I →
    ∃ y : Vec R, (∀ j, y j - x j ∈ I) ∧ y k = 1 ∧ aeval y f = 0 ∧ value y s = 0

theorem lifts [Algebra ℚ R] {P : Polynomial ℚ} {f : Z} {t : R} {d : ℕ}
    (hf : f.IsHomogeneous d)
    (good : ∀ (L : Type u) [Field L] [CharZero L], ∀ s : L,
      Polynomial.aeval s P ≠ 0 → GoodJacobian f s)
    (ht : IsUnit (Polynomial.aeval t P)) : Lifts f t := by
  intro I hI k x hk ha hb
  obtain ⟨w,hw,e,g⟩ := solve _ _ (I.neg_mem ha) (I.neg_mem hb)
    (full good ht hI hk ha hb)
  refine ⟨(1-w k) • (x+w),?_,?_,?_,?_⟩
  · intro j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    convert I.sub_mem (hw j) (I.mul_mem_right (x j+w j) (hw k)) using 1
    ring
  · rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,hk]
    linear_combination -sqzero hI (hw k) (hw k)
  · rw [scale hf,taylor hI x hw,e,add_neg_cancel,mul_zero]
  · rw [scale_value,taylor_vary hI x hw,g,add_neg_cancel,mul_zero]

/-- Both complete intersections have the relative lifting property
over the same principal open, for every test algebra. -/
theorem smooth_charts :
    ∃ P : Polynomial ℚ, P.eval 0 ≠ 0 ∧
    (∀ (L : Type u) [Field L] [CharZero L], ∀ s : L, Polynomial.aeval s P ≠ 0 →
      BaseFree s ∧ GoodJacobian Q s ∧ GoodJacobian Fz s) ∧
    ∀ (A : Type u) [CommRing A] [Algebra ℚ A], ∀ t : A,
      IsUnit (Polynomial.aeval t P) → Lifts Fz t ∧ Lifts Q t := by
  obtain ⟨P,hP,h⟩ := principal_open_certified.{u}
  refine ⟨P,hP,h,?_⟩
  intro A _ _ t ht
  exact ⟨lifts Fz_hom (fun L _ _ s hs => (h L s hs).2.2) ht,
    lifts Q_hom (fun L _ _ s hs => (h L s hs).2.1) ht⟩
end DMM.Lift
