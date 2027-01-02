import DMM.Connected
import DMM.TorsionLift
import Mathlib.RingTheory.Ideal.Colon

/-! Local reducedness away from the origin implies global reducedness
when the first coordinate is regular. Indeed the colon ideal of a
nilpotent class vanishes only at the origin, so a power of the regular
coordinate kills the class. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K] [IsAlgClosed K] {f g : Four K}

theorem radical_from_local
    (hx : Connected.Regular (Ideal.span {f,g}) (X 0))
    (hl : ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → aeval x g = 0 →
      ∀ a ∈ (Ideal.span {f,g}).radical, ∃ b ∉ RingHom.ker (eval x), b*a ∈ Ideal.span {f,g}) :
    (Ideal.span {f,g}).IsRadical := by
  intro a ha
  let I := Ideal.span ({f,g} : Set (Four K))
  let J := I.colon {a}
  have inc : I ≤ J := by
    intro p hp
    exact Submodule.mem_colon_singleton.mpr (I.mul_mem_right a hp)
  have h : X 0 ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K),mem_vanishingIdeal_iff]
    intro x hm
    by_cases hz : x = 0
    · rw [hz,aeval_X]; rfl
    obtain ⟨b,hb,he⟩ := hl x hz (hm f (inc (Ideal.subset_span (by simp))))
      (hm g (inc (Ideal.subset_span (by simp)))) a ha
    exact (hb (hm b (Submodule.mem_colon_singleton.mpr he))).elim
  obtain ⟨n,hn⟩ := h
  exact Connected.powers hx n a (Submodule.mem_colon_singleton.mp hn)

theorem vanishing_from_local
    (hx : Connected.Regular (Ideal.span {f,g}) (X 0))
    (hl : ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → aeval x g = 0 →
      ∀ a ∈ (Ideal.span {f,g}).radical, ∃ b ∉ RingHom.ker (eval x), b*a ∈ Ideal.span {f,g}) :
    vanishingIdeal K {x : Fin 4 → K | x ≠ 0 ∧ aeval x f = 0 ∧ aeval x g = 0} =
      Ideal.span {f,g} := by
  apply le_antisymm
  · intro p hp
    apply hx
    apply radical_from_local hx hl
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K),mem_vanishingIdeal_iff]
    intro x hm
    rw [map_mul,aeval_X]
    by_cases hz : x = 0
    · rw [hz,Pi.zero_apply,zero_mul]
    · rw [mem_vanishingIdeal_iff.mp hp x ⟨hz,hm f (Ideal.subset_span (by simp)),
        hm g (Ideal.subset_span (by simp))⟩,mul_zero]
  · apply Ideal.span_le.mpr
    intro p hp
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl
    · exact hx.2.1
    · exact hx.2.2

theorem prime_from_local
    (hx : Connected.Regular (Ideal.span {f,g}) (X 0))
    (hl : ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → aeval x g = 0 →
      ∀ a ∈ (Ideal.span {f,g}).radical, ∃ b ∉ RingHom.ker (eval x), b*a ∈ Ideal.span {f,g})
    (hprime : (vanishingIdeal K {x : Fin 4 → K | x ≠ 0 ∧ aeval x f = 0 ∧ aeval x g = 0}).IsPrime) :
    (Ideal.span {f,g}).IsPrime := by
  rwa [← vanishing_from_local hx hl]

end DMM.Specialize
