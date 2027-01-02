import DMM.RegularNormal
import DMM.ConnectedCone
import DMM.JacobianVariation

/-! If the normal section on the quadric has independent gradients,
its punctured cone has prime vanishing ideal. This concerns the section
on the quadric itself, before any pullback along the elliptic cover. -/
noncomputable section
namespace DMM.RegularNormal
open MvPolynomial DMM.Specialize
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem cone_prime_of_gradient {t : K}
    (hr : ∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → B t (point x) = 0 →
      RankTwo x (q (indets K)) (B (C t) (indets K))) :
    (vanishingIdeal K {v : Fin 4 → K | v ≠ 0 ∧ q (point v) = 0 ∧ B t (point v) = 0}).IsPrime := by
  have h := cone_prime_of_rank (first_regular t) (second_regular t)
    (fun x hx hq hb => hr x hx ((eval_q x).symm.trans hq) ((eval_octic t x).symm.trans hb))
    (fun x k hk hq hb => ⟨q_line hk ((eval_q x).symm.trans hq),
      octic_line hk ((eval_octic t x).symm.trans hb)⟩) (normal_nonempty t)
  simpa only [eval_q,eval_octic] using h

theorem cone_prime {t : K} (h : GoodJacobian Q t) :
    (vanishingIdeal K {v : Fin 4 → K | v ≠ 0 ∧ q (point v) = 0 ∧ B t (point v) = 0}).IsPrime :=
  cone_prime_of_gradient ((goodJacobian_Q_iff t).mp h)

end DMM.RegularNormal
