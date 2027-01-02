import DMM.OcticOrigin

/-! A reducible octic would have two nonunit factors meeting the
quadric at a nonzero point. Both terms in its product rule vanish
there, contradicting the Jacobian condition on this intersection. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K]

lemma gradient_product_zero {x : Fin 4 → K} {p r : Four K}
    (hp : aeval x p = 0) (hr : aeval x r = 0) : gradientAt x (p*r) = 0 := by
  rw [aeval_eq_eval] at hp hr
  funext i
  simp only [gradientAt,pderiv_mul,map_add,map_mul,hr,hp,mul_zero,zero_mul,add_zero]
  rfl

theorem octic_prime [CharZero K] [IsAlgClosed K] {t : K} (h : GoodJacobian Q t) :
    Prime (B (C t) (indets K)) := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    have hne := (hu.map (aeval (0:Fin 4 → K))).ne_zero
    rw [← axis_origin,axis_octic] at hne
    simp at hne
  · intro p r he
    by_contra! hbad
    have hp := octic_factor_origin (t := t) (d := p) ⟨r,he⟩ hbad.1
    have hr := octic_factor_origin (t := t) (d := r) ⟨p,he.trans (mul_comm _ _)⟩ hbad.2
    have hq : aeval (0:Fin 4 → K) (MvPolynomial.map (algebraMap ℤ K) Q) = 0 := by
      rw [aeval_eq_eval,eval_integral_form,aeval_Q]
      simp [q,point]
    obtain ⟨x,hx,hQ,hp',hr'⟩ := three_polys _ _ _ hq hp hr
    rw [aeval_eq_eval,eval_integral_form] at hQ
    have hb : B t (point x) = 0 := by
      rw [← eval_octic,he,map_mul,hp',zero_mul]
    have rank := h x hx hQ hb
    obtain ⟨i,j,hij⟩ := (pair_minor_iff _ _).mp rank
    rw [he,gradient_product_zero hp' hr'] at hij
    simp at hij

end DMM.Specialize
