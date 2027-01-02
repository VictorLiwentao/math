import DMM.ConnectedComponents

/-! Each punctured-cone point lies on a line through the vertex. The
minimal prime beneath this line is independent of the chosen point, and
its entire punctured zero locus is contained in the original cone. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem cone_prime_of_rank {f g : Four K}
    (hx : DMM.Connected.Regular (Ideal.span {f,g}) (X 0))
    (hy : DMM.Connected.Regular (Ideal.span {f,g} ⊔ Ideal.span {X 0}) (X 3))
    (hr : ∀ x : Fin 4 → K, x ≠ 0 → aeval x f = 0 → aeval x g = 0 → RankTwo x f g)
    (hs : ∀ v : Fin 4 → K, ∀ k, v k ≠ 0 → aeval v f = 0 → aeval v g = 0 →
      lineMap v k f = 0 ∧ lineMap v k g = 0)
    (hn : ∃ v : Fin 4 → K, v ≠ 0 ∧ aeval v f = 0 ∧ aeval v g = 0) :
    (vanishingIdeal K {v : Fin 4 → K | v ≠ 0 ∧ aeval v f = 0 ∧ aeval v g = 0}).IsPrime := by
  let S := {v : Fin 4 → K | v ≠ 0 ∧ aeval v f = 0 ∧ aeval v g = 0}
  have component (v : Fin 4 → K) (hv : v ∈ S) :
      ∃ P ∈ (Ideal.span {f,g}).minimalPrimes,
        P < vertex K ∧ P ≤ RingHom.ker (aeval (R:=K) v) := by
    have ex : ∃ k, v k ≠ 0 := by
      by_contra! h
      exact hv.1 (funext h)
    obtain ⟨k,hk⟩ := ex
    obtain ⟨hf,hg⟩ := hs v k hk hv.2.1 hv.2.2
    have inc : Ideal.span {f,g} ≤ RingHom.ker (lineMap v k) := by
      apply Ideal.span_le.mpr
      intro p hp
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl
      · exact hf
      · exact hg
    have hl : (RingHom.ker (lineMap v k)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P,hP,hL⟩ := Ideal.exists_minimalPrimes_le inc
    exact ⟨P,hP,hL.trans_lt (line_lt_vertex v k),hL.trans (line_le_point hk)⟩
  obtain ⟨v,hv⟩ := hn
  obtain ⟨P,hP,hlt,_⟩ := component v hv
  have he : vanishingIdeal K S = P := by
    apply le_antisymm
    · intro p hp
      by_contra h
      obtain ⟨x,hx0,hxP,hxp⟩ := avoid_vertex hP.1.1 hlt h
      exact hxp ((mem_vanishingIdeal_iff.mp hp) x ⟨hx0,
        hxP f (hP.1.2 (Ideal.subset_span (by simp))),
        hxP g (hP.1.2 (Ideal.subset_span (by simp)))⟩)
    · intro p hp
      rw [mem_vanishingIdeal_iff]
      intro x hxS
      obtain ⟨Q,hQ,hlt',hQx⟩ := component x hxS
      rw [connected_of_rank hx hy hr hP hQ hlt.le hlt'.le] at hp
      exact hQx hp
  exact he.symm ▸ hP.1.1

end DMM.Specialize
