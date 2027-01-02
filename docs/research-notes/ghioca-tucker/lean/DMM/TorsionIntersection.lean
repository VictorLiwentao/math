import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Basic

/-! An affine intersection criterion for lifting points from the conic.
A system of fewer than n equations with one solution in n variables
over an algebraically closed field cannot have this as its only solution. -/

noncomputable section
namespace DMM
open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

def fixFirst (z : Fin n → K) (k : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun j => if j.val < k then C (z j) else X j)

lemma fixFirst_strict (z : Fin n → K) {k : ℕ} (h : k < n) :
    RingHom.ker (fixFirst z k) < RingHom.ker (fixFirst z (k+1)) := by
  have comp : (fixFirst z (k+1)).comp (fixFirst z k) = fixFirst z (k+1) := by
    apply algHom_ext
    intro j
    by_cases hj : j.val < k
    · simp [fixFirst,hj,not_lt_of_ge hj.le,algebraMap_eq]
    · simp [fixFirst,hj]
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    change fixFirst z k p = 0 at hp
    change fixFirst z (k+1) p = 0
    rw [← comp,AlgHom.comp_apply,hp,map_zero]
  · intro he
    let j : Fin n := ⟨k,h⟩
    have h1 : X j - C (z j) ∈ RingHom.ker (fixFirst z (k+1)) := by
      simp [RingHom.mem_ker,fixFirst,j,algebraMap_eq]
    have h2 := he h1
    have h3 : (X j : MvPolynomial (Fin n) K) = C (z j) := by
      simpa [RingHom.mem_ker,fixFirst,j,algebraMap_eq,sub_eq_zero] using h2
    have h4 := congrArg (aeval (fun _ : Fin n => z j + 1)) h3
    simp at h4

lemma fixFirst_height (z : Fin n → K) (k : ℕ) (h : k ≤ n) :
    (k : ℕ∞) ≤ (RingHom.ker (fixFirst z k)).height := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    have : (RingHom.ker (fixFirst z k)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (fixFirst z (k+1))).IsPrime := RingHom.ker_isPrime _
    exact (add_le_add_left (ih (Nat.le_of_succ_le h)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (fixFirst_strict z h))

lemma fixFirst_eval (z : Fin n → K) :
    (aeval (R := K) z).comp (fixFirst z n) = aeval z := by
  apply algHom_ext
  intro j
  simp [fixFirst]

theorem second_common_point [IsAlgClosed K] (z : Fin n → K)
    (S : Finset (MvPolynomial (Fin n) K)) (hc : S.card < n)
    (hz : ∀ f ∈ S, aeval z f = 0) :
    ∃ y : Fin n → K, y ≠ z ∧ ∀ f ∈ S, aeval y f = 0 := by
  let I := Ideal.span (S : Set (MvPolynomial (Fin n) K))
  have hs : I ≤ RingHom.ker (aeval (R := K) z) := by
    apply Ideal.span_le.mpr
    exact fun f hf => hz f hf
  have ht : I ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_isPrime _).ne_top hs
  obtain ⟨P,hP⟩ := Ideal.nonempty_minimalPrimes ht
  by_contra bad
  have he : RingHom.ker (fixFirst z n) ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro p hp y hy
    have : y = z := by
      by_contra hn
      exact bad ⟨y,hn,fun f hf => hy f (Ideal.subset_span hf)⟩
    subst y
    change fixFirst z n p = 0 at hp
    change aeval z p = 0
    rw [← fixFirst_eval,AlgHom.comp_apply,hp,map_zero]
  have inc : I.radical ≤ P := (Ideal.radical_mono hP.1.2).trans_eq hP.1.1.radical
  have bound := (fixFirst_height z n le_rfl).trans (Ideal.height_mono (he.trans inc))
  exact (not_le_of_gt hc) (ENat.natCast_le_natCast.mp
    (bound.trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := S) hP)))

end DMM
