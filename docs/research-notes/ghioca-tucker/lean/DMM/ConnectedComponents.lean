import DMM.Connected
import DMM.RegularPrime
import DMM.TorsionDensity
import Mathlib.RingTheory.Finiteness.Ideal

/-! Connectedness and Jacobian rank force a unique cone component through
the vertex. The powers in the separation test account for possibly
nonreduced equations. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

lemma two_parts {R : Type*} [CommRing R] [IsNoetherianRing R] {I P Q : Ideal R}
    (_hp : P ∈ I.minimalPrimes) (hq : Q ∈ I.minimalPrimes) (hne : P ≠ Q) :
    ∃ A B : Ideal R, A ≤ P ∧ B ≤ Q ∧ A * B ≤ I ∧
      ∀ M : Ideal R, M.IsPrime → A ⊔ B ≤ M →
        P ≤ M ∧ ∃ T ∈ I.minimalPrimes, T ≠ P ∧ T ≤ M := by
  classical
  let S := I.minimalPrimes \ {P}
  have hfin : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).sdiff
  let J := sInf S
  have hj : J ≤ Q := sInf_le ⟨hq,hne.symm⟩
  have prod : P * J ≤ I.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    apply le_sInf
    intro T ht
    by_cases he : T = P
    · rw [he]
      exact Ideal.mul_le_left
    · exact (show P * J ≤ J from Ideal.mul_le_right).trans (show J ≤ T from sInf_le ⟨ht,he⟩)
  obtain ⟨m,hm⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨P^(m+1),J^(m+1),Ideal.pow_le_self m.succ_ne_zero,
    (Ideal.pow_le_self m.succ_ne_zero).trans hj,?_,?_⟩
  · rw [← mul_pow]
    exact (Ideal.pow_le_pow_right (Nat.le_succ m)).trans ((Ideal.pow_right_mono prod _).trans hm)
  · intro M hM h
    have hp' : P ≤ M := Ideal.IsPrime.le_of_pow_le (le_sup_left.trans h)
    have hj' : J ≤ M := Ideal.IsPrime.le_of_pow_le (le_sup_right.trans h)
    have hle : hfin.toFinset.inf id ≤ M := by
      rw [Finset.inf_id_eq_sInf,hfin.coe_toFinset]
      exact hj'
    obtain ⟨T,hT,hTM⟩ := hM.inf_le'.mp hle
    obtain ⟨ht,htp⟩ := hfin.mem_toFinset.mp hT
    exact ⟨hp',T,ht,htp,hTM⟩

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem connected_of_rank {f g : Four K}
    (hx : DMM.Connected.Regular (Ideal.span {f,g}) (X 0))
    (hy : DMM.Connected.Regular (Ideal.span {f,g} ⊔ Ideal.span {X 0}) (X 3))
    (hr : ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → aeval x g = 0 → RankTwo x f g)
    {P Q : Ideal (Four K)}
    (hp : P ∈ (Ideal.span {f,g}).minimalPrimes) (hq : Q ∈ (Ideal.span {f,g}).minimalPrimes)
    (hpv : P ≤ vertex K) (hqv : Q ≤ vertex K) : P = Q := by
  by_contra hne
  obtain ⟨A,B,ha,hb,hab,meet⟩ := two_parts hp hq hne
  have vert (i : Fin 4) : X i ∈ (A ⊔ B).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),mem_vanishingIdeal_iff]
    intro x h
    by_cases hz : x = 0
    · rw [hz,aeval_X]; rfl
    have inc : A ⊔ B ≤ RingHom.ker (eval x) := fun p hm => h p hm
    obtain ⟨hpx,T,hT,htp,htx⟩ := meet _ (RingHom.ker_isPrime _) inc
    have rank := hr x hz (hpx (hp.1.2 (Ideal.subset_span (by simp))))
      (hpx (hp.1.2 (Ideal.subset_span (by simp))))
    exact (htp (unique_minimal_of_rank rank hT hp htx hpx)).elim
  exact DMM.Connected.inseparable hx hy hp hq hpv hqv
    (RingHom.ker_isPrime _).ne_top ha hb hab (vert 0) (vert 3)
end DMM.Specialize
