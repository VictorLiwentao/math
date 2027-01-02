import DMM.ObstructionAmbientLifts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Rigidity of base-free polynomial representatives.
No analytic hypotheses or degree comparison are necessary. -/
namespace DMM
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K] [IsAlgClosed K]
  {g h : P3 K → P3 K} {G : ProjectiveLift g} {H : ProjectiveLift h}
  {m n : ℕ}

/-- A base-free tuple has no common prime divisor: the ideal generated
by it contains high powers of two nonassociated coordinate functions. -/
lemma no_common_prime {w : Fin 4 → Four K} (hw : ∀ x i, aeval x (w i) = G.map x i)
    {p : Four K} (hp : Prime p) : ∃ i, ¬ p ∣ w i := by
  by_contra! all
  obtain ⟨d,hd⟩ := Pencil.high_degree K (f := w) (by
    intro x hx
    by_contra hn
    exact G.free x hn (funext fun i => (hw x i).symm.trans (hx i)))
  have sub : Ideal.span (Set.range w) ≤ Ideal.span {p} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (all j)
  have div (i : Fin 4) : p ∣ X i := hp.dvd_of_dvd_pow
    (Ideal.mem_span_singleton.mp (sub (hd d le_rfl _ (isHomogeneous_X_pow i d))))
  have d01 : (X (0 : Fin 4) : Four K) ∣ X 1 :=
    (hp.irreducible.associated_of_dvd X_prime.irreducible (div 0)).dvd'.trans (div 1)
  obtain ⟨a,ha⟩ := d01
  have e := congrArg (aeval (R := K) (![0,1,0,0] : Fin 4 → K)) ha
  simp at e

/-- Cancel each prime of the denominator using a component avoiding
that prime. This works over a UFD even without chosen gcds. -/
lemma tuple_cancel {w : Fin 4 → Four K} (hw : ∀ x i, aeval x (w i) = G.map x i)
    (a b : Four K) (hn : a ≠ 0) (div : ∀ i, a ∣ b * w i) : a ∣ b := by
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing b with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ a p ha hp ih =>
    obtain ⟨i,hi⟩ := no_common_prime hw hp
    have pb := (hp.dvd_or_dvd ((dvd_mul_right p a).trans (div i))).resolve_right hi
    obtain ⟨b,rfl⟩ := pb
    apply mul_dvd_mul_left
    apply ih b ha
    intro j
    have e := div j
    rw [mul_assoc p b] at e
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp e

lemma lift_cross {w v : Fin 4 → Four K} (hw : ∀ x i, aeval x (w i) = G.map x i)
    (hv : ∀ x i, aeval x (v i) = H.map x i) (eq : g = h) (i j : Fin 4) :
    w i * v j = w j * v i := by
  apply mul_left_cancel₀ (show (X (0 : Fin 4) : Four K) ≠ 0 from X_prime.ne_zero)
  apply MvPolynomial.funext
  intro x
  change aeval x (X 0 * (w i * v j)) = aeval x (X 0 * (w j * v i))
  simp only [map_mul,aeval_X,hw,hv]
  by_cases hx : x = 0
  · simp [hx]
  have e := (G.lift x hx).trans ((congrFun eq _).trans (H.lift x hx).symm)
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp e
  rw [← hc]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem lifts_proportional (gf : PresentedByForms G m) (hf : PresentedByForms H n)
    (eq : g = h) : ∃ c : K, c ≠ 0 ∧ ∀ x, G.map x = c • H.map x := by
  obtain ⟨w,_,hw⟩ := gf
  obtain ⟨v,_,hv⟩ := hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (G.free 1 one_ne_zero)
  have hn : w j ≠ 0 := by
    intro h0
    exact hj (by rw [← hw,h0,map_zero]; rfl)
  have cross := lift_cross hw hv eq
  have dv : w j ∣ v j := by
    apply tuple_cancel hw _ _ hn
    intro i
    rw [mul_comm,cross i j]
    exact dvd_mul_right _ _
  have nv : v j ≠ 0 := by
    intro e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (H.free 1 one_ne_zero)
    have z := cross i j
    rw [e,mul_zero] at z
    have z' := (mul_eq_zero.mp z.symm).resolve_left hn
    exact hi (by rw [← hv,z',map_zero]; rfl)
  have dw : v j ∣ w j := by
    apply tuple_cancel hv _ _ nv
    intro i
    rw [cross j i]
    exact dvd_mul_left _ _
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd dw dv
  obtain ⟨c,hc,he⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  refine ⟨c,hc.ne_zero,fun x => ?_⟩
  ext i
  have same : w i = C c * v i := by
    apply mul_right_cancel₀ nv
    rw [cross i j,← hu,he]
    ring
  rw [← hw,same,map_mul,aeval_C,hv]
  rfl
end
end DMM
