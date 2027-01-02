import DMM.StableDeep

/-! Local reducedness at every full-rank point. The tangent fields
preserve a minimal prime through the point. In each positive degree the
projected radial field acts by a unit on the associated graded, yet maps
that prime to the next filtration step. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K] [CharZero K]
  {f g : Four K} {x : Fin 4 → K} {i j : Fin 4}

theorem local_reduced (hr : RankTwo x f g) (hf : aeval x f = 0) (hg : aeval x g = 0)
    (a : Four K) (ha : a ∈ (Ideal.span {f,g}).radical) :
    ∃ b ∉ RingHom.ker (eval x), b*a ∈ Ideal.span {f,g} := by
  have h : Ideal.span {f,g} ≤ atIdeal x := by
    apply Ideal.span_le.mpr
    intro p hp
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl
    · exact hf
    · exact hg
  have hm : (atIdeal x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hp,hx⟩ := Ideal.exists_minimalPrimes_le h
  obtain ⟨i,j,hij⟩ := (pair_minor_iff _ _).mp hr
  have hd : eval x (jac f g i j) ≠ 0 := by
    simpa only [jac,map_sub,map_mul,gradientAt] using hij
  exact denominator hm.ne_top (fun n =>
    stable_deep (fun k => stable_minimal hp hx (tangent_stable f g i j k)) hf hg hx hd n
    ((hp.1.1.radical_le_iff.mpr hp.1.2) ha))
end DMM.Specialize
