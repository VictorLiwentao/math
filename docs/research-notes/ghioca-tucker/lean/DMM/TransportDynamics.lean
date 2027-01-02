import DMM.TransportEquations

/-! Transport of the commutation and image identities. -/
namespace DMM.Transport
open Set Function
noncomputable section
variable {K L : Type*} [Field K] [Field L] (e : K ≃+* L)

lemma commute {t : K} (ht : BaseFree t) {n : ℕ} {g : P3 K → P3 K}
    (hc : Function.Commute ((projectiveMap t ht)^[n]) g) :
    Function.Commute ((projectiveMap (e t) (baseFree e ht))^[n]) (conjugate e g) := by
  intro p
  obtain ⟨x,rfl⟩ := (projEquiv e).surjective p
  change (projectiveMap (e t) (baseFree e ht))^[n] (conjugate e g (plane e x)) =
    conjugate e g ((projectiveMap (e t) (baseFree e ht))^[n] (plane e x))
  have sem := (quintic_semi e ht).iterate_right n
  rw [← conjugate_semi e g x,← sem,← sem,← conjugate_semi e g,hc x]

lemma collision {t : K} {g : P3 K → P3 K} {a b : ℕ}
    (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    (conjugate e g)^[a] '' locus (onCurve (e t)) =
      (conjugate e g)^[b] '' locus (onCurve (e t)) := by
  rw [← curve_image,← transport_image e (conjugate_semi e g),
    ← transport_image e (conjugate_semi e g),hit]
end
end DMM.Transport
