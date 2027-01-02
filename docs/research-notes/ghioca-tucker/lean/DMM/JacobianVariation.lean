import DMM.JacobianFamily
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Uniform control of the exceptional set of parameters. A single
rational polynomial controls the bad fibers in every characteristic-zero
field of the chosen universe, including transcendental extensions. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
universe u

lemma aeval_rat_coeff {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K) (p : Z) :
    aeval x (MvPolynomial.map (algebraMap ℤ ℚ) p) = aeval x p := by
  change eval₂ (algebraMap ℚ K) x (MvPolynomial.map (algebraMap ℤ ℚ) p) =
    eval₂ (algebraMap ℤ K) x p
  rw [eval₂_map,Subsingleton.elim ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)]

lemma rank_at_zero {K : Type*} [Field K] {f : Z} (h : NoPoint (J f) K) :
    GoodJacobian f (0 : K) := by
  intro x hx he hb
  rw [map_zero,← reduce_B0]
  exact (noPoint_iff_rank f K).mp h x hx he ((aeval_B0 x).trans hb)

set_option maxHeartbeats 600000 in
theorem jacobian_polynomial {f : Z} {d : ℕ} (hf : f.IsHomogeneous d) (h : NoPoint (J f) ℂ) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ ∀ (K : Type u) [Field K] [CharZero K] (t : K),
      ¬ GoodJacobian f t → Polynomial.aeval (-t⁻¹) p = 0 := by
  let F (i : EquationIndex) := MvPolynomial.map (algebraMap ℤ ℚ) (jBase f i)
  let G (i : EquationIndex) := MvPolynomial.map (algebraMap ℤ ℚ) (jShift f i)
  have A : ∀ i, (F i).IsHomogeneous (jDegree d i) := fun i => (jBase_hom hf i).map _
  have B : ∀ i, (G i).IsHomogeneous (jDegree d i) := fun i => (jShift_hom hf i).map _
  have good : ∀ x : Fin 4 → ℂ, (∀ i, aeval x (F i) = 0) → x = 0 := by
    intro x hx
    simp only [F,aeval_rat_coeff] at hx
    by_contra hn
    apply h x hn
    rintro _ (rfl|rfl|⟨i,j,rfl⟩)
    · exact hx none
    · exact hx (some none)
    · exact hx (some (some (i,j)))
  obtain ⟨p,hp,he⟩ := Pencil.linear_pencil_bound ℂ F G A B good
  refine ⟨p,hp,?_⟩
  intro K _ _ t bad
  obtain ⟨x,hx,e⟩ := bad_equations bad
  apply he K t x hx
  simpa only [F,G,aeval_rat_coeff] using e

variable {K : Type u} [Field K] [CharZero K]

theorem finite_bad_jacobian {f : Z} {d : ℕ} (hf : f.IsHomogeneous d) (h : NoPoint (J f) ℂ)
    (K : Type u) [Field K] [CharZero K] :
    {t : K | ¬ GoodJacobian f t}.Finite := by
  obtain ⟨p,hp,he⟩ := jacobian_polynomial.{u} hf h
  apply Set.Finite.of_injOn (f := fun t : K => -t⁻¹) _ _ (p.rootSet_finite K)
  · exact fun t ht => Polynomial.mem_rootSet.mpr ⟨hp,he K t ht⟩
  · intro t _ s _ e
    simpa using e

theorem jacobian_transcendental {f : Z} {d : ℕ} (hf : f.IsHomogeneous d)
    (h : NoPoint (J f) ℂ) {t : K} (ht : Transcendental ℚ t) : GoodJacobian f t := by
  obtain ⟨p,hp,he⟩ := jacobian_polynomial.{u} hf h
  intro x hx hz hb
  by_contra bad
  have ha : IsAlgebraic ℚ (-t⁻¹) :=
    ⟨p,hp,he K t (fun hh => bad (hh x hx hz hb))⟩
  exact ht (by simpa using ha.neg.inv)

omit [CharZero K] in
lemma goodJacobian_Q_iff (t : K) :
    GoodJacobian Q t ↔ ∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → B t (point x) = 0 →
      RankTwo x (q (indets K)) (B (C t) (indets K)) := by
  simp only [GoodJacobian,reduce_Q,aeval_Q]

omit [CharZero K] in
lemma goodJacobian_Fz_iff (t : K) :
    GoodJacobian Fz t ↔ ∀ x : Fin 4 → K, x ≠ 0 → onCurve t (point x) →
      RankTwo x (fz (indets K)) (B (C t) (indets K)) := by
  simp only [GoodJacobian,reduce_Fz,aeval_Fz,onCurve]
  exact ⟨fun h x hx e => h x hx e.2 e.1,fun h x hx f b => h x hx ⟨b,f⟩⟩

theorem JQ_generic (h : NoPoint (J Q) ℂ) {t : K} (ht : Transcendental ℚ t) :
    ∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → B t (point x) = 0 →
      RankTwo x (q (indets K)) (B (C t) (indets K)) :=
  (goodJacobian_Q_iff t).mp (jacobian_transcendental Q_hom h ht)

theorem JFz_generic (h : NoPoint (J Fz) ℂ) {t : K} (ht : Transcendental ℚ t) :
    ∀ x : Fin 4 → K, x ≠ 0 → onCurve t (point x) →
      RankTwo x (fz (indets K)) (B (C t) (indets K)) :=
  (goodJacobian_Fz_iff t).mp (jacobian_transcendental Fz_hom h ht)

end DMM.Specialize
