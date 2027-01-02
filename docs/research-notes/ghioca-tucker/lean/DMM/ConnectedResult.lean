import DMM.ConnectedCone
import DMM.ConnectedCurve

/-! The rank condition for the two residual equations makes the
punctured affine cone of the curve irreducible. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

theorem curve_prime_of_rank {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {t : K}
    (hr : ∀ x : Fin 4 → K, x ≠ 0 → onCurve t (point x) →
      RankTwo x (fz (indets K)) (B (C t) (indets K))) :
    (vanishingIdeal K {v : Fin 4 → K | v ≠ 0 ∧ onCurve t (point v)}).IsPrime := by
  have es : {v : Fin 4 → K | v ≠ 0 ∧ onCurve t (point v)} =
      {v : Fin 4 → K | v ≠ 0 ∧ aeval v (fz (indets K)) = 0 ∧
        aeval v (B (C t) (indets K)) = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq,onCurve,eval_octic,eval_third]
    tauto
  rw [es]
  apply cone_prime_of_rank (DMM.Connected.first_regular t) (DMM.Connected.second_regular t)
  · intro x hx hf hg
    rw [eval_octic] at hg
    rw [eval_third] at hf
    exact hr x hx ⟨hg,hf⟩
  · intro v k hk hf hg
    rw [eval_octic] at hg
    rw [eval_third] at hf
    exact ⟨third_line hk hf,octic_line hk hg⟩
  · obtain ⟨v,hv,hc,_⟩ := curve_meets_tangent t 0
    exact ⟨v,hv,(eval_third v).trans hc.2,(eval_octic t v).trans hc.1⟩

end DMM.Specialize
