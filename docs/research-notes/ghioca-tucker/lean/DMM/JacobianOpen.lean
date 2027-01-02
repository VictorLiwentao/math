import DMM.JacobianVariation
import DMM.Variation
import Mathlib.Algebra.Polynomial.Reverse

/-! One rational principal open containing zero on which the endomorphisms
have no base points and both projective Jacobian matrices have full rank. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
universe u

lemma base_polynomial :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ ∀ (K : Type u) [Field K] [CharZero K] (t : K),
      ¬ BaseFree t → Polynomial.aeval (-t⁻¹) p = 0 := by
  let G (i : Fin 4) := if i = 3 then Variation.delta else 0
  have hG (i) : (G i).IsHomogeneous 5 := by
    unfold G
    split
    · exact Variation.delta_deg
    · exact isHomogeneous_zero _ _ _
  obtain ⟨p,hp,h⟩ := Pencil.linear_pencil_bound (m := fun _ => 5) ℂ Variation.forms G Variation.forms_deg hG
    Variation.good_at_zero
  refine ⟨p,hp,?_⟩
  intro K _ _ t bad
  unfold BaseFree at bad
  push Not at bad
  obtain ⟨x,hx,e⟩ := bad
  apply h K t x hx
  intro i
  rw [Variation.forms_eval]
  refine Eq.trans ?_ (show coneMap t x i = 0 from congrFun e i)
  fin_cases i <;> simp [G,Variation.delta_eval,coneMap,vector,F,point]
  ring

def clearDenominators (p : Polynomial ℚ) : Polynomial ℚ :=
  p.reverse.comp (-Polynomial.X)

lemma clear_at_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    (clearDenominators p).eval 0 ≠ 0 := by
  rw [clearDenominators,Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,
    neg_zero,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

lemma clear_at_root {K : Type*} [Field K] [CharZero K] {p : Polynomial ℚ}
    {t : K} (ht : t ≠ 0) (he : Polynomial.aeval (-t⁻¹) p = 0) :
    Polynomial.aeval t (clearDenominators p) = 0 := by
  let : Invertible (-t⁻¹) := invertibleOfNonzero (neg_ne_zero.mpr (inv_ne_zero ht))
  rw [clearDenominators,Polynomial.aeval_comp,map_neg,Polynomial.aeval_X,Polynomial.aeval_def]
  have e := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℚ K) (-t⁻¹) p).mpr
    (by rwa [Polynomial.aeval_def] at he)
  simpa only [invOf_eq_inv,inv_neg,inv_inv] using e

/-- No nonzero common zero over ℂ implies the same conclusion over
every characteristic-zero field. Use the Nullstellensatz over ℚ for
the powers of the four variables, then evaluate in the target field. -/
theorem noPoint_of_complex {S : Set Z} (h : NoPoint S ℂ)
    (K : Type*) [Field K] [CharZero K] : NoPoint S K := by
  let F (p : S) := MvPolynomial.map (algebraMap ℤ ℚ) p.val
  have good : ∀ x : Fin 4 → ℂ, (∀ i, aeval x (F i) = 0) → x = 0 := by
    intro x hx
    by_contra hn
    apply h x hn
    intro p hp
    rw [← aeval_rat_coeff]
    exact hx ⟨p,hp⟩
  obtain ⟨d,hd⟩ := Pencil.pencil_degree ℂ good
  intro x hx e
  have hle : Ideal.span (Set.range F) ≤ RingHom.ker (aeval (R := ℚ) x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change aeval x (F p) = 0
    exact (aeval_rat_coeff x p.val).trans (e _ p.property)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  have hn : aeval x ((X j : Four ℚ)^d) = 0 :=
    hle (hd d le_rfl _ (isHomogeneous_X_pow j d))
  rw [map_pow,aeval_X] at hn
  exact pow_ne_zero d hj hn

theorem principal_open (hq : NoPoint (J Q) ℂ) (hz : NoPoint (J Fz) ℂ) :
    ∃ P : Polynomial ℚ, P.eval 0 ≠ 0 ∧ ∀ (K : Type u) [Field K] [CharZero K],
      ∀ t : K, Polynomial.aeval t P ≠ 0 →
        BaseFree t ∧ GoodJacobian Q t ∧ GoodJacobian Fz t := by
  obtain ⟨f,hf,h₁⟩ := base_polynomial.{u}
  obtain ⟨g,hg,h₂⟩ := jacobian_polynomial.{u} Q_hom hq
  obtain ⟨h,hh,h₃⟩ := jacobian_polynomial.{u} Fz_hom hz
  refine ⟨clearDenominators f * clearDenominators g * clearDenominators h,?_,?_⟩
  · rw [Polynomial.eval_mul,Polynomial.eval_mul]
    exact mul_ne_zero (mul_ne_zero (clear_at_zero hf) (clear_at_zero hg)) (clear_at_zero hh)
  intro K _ _ t hP
  by_cases ht : t = 0
  · subst t
    exact ⟨basefree_zero K,rank_at_zero (noPoint_of_complex hq K),rank_at_zero (noPoint_of_complex hz K)⟩
  rw [map_mul,map_mul] at hP
  obtain ⟨e,h₃'⟩ := mul_ne_zero_iff.mp hP
  obtain ⟨h₁',h₂'⟩ := mul_ne_zero_iff.mp e
  exact ⟨Classical.byContradiction (fun bad => h₁' (clear_at_root ht (h₁ K t bad))),
    Classical.byContradiction (fun bad => h₂' (clear_at_root ht (h₂ K t bad))),
    Classical.byContradiction (fun bad => h₃' (clear_at_root ht (h₃ K t bad)))⟩

end DMM.Specialize
