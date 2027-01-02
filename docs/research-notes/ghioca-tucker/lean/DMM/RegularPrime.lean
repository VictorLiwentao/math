import DMM.RegularPrimeTangent
import DMM.RegularPrimeHeight

/-! At a rank-two point of a two-equation intersection in four-space,
there is only one irreducible component. A second component would give
a chain of five strict prime inclusions below the evaluation ideal.
The two top strict inclusions are certified by tangent derivations. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

theorem unique_minimal_of_rank {x : Fin 4 → K} {f g : Four K} {P Q : Ideal (Four K)}
    (hr : RankTwo x f g) (hp : P ∈ (Ideal.span {f,g}).minimalPrimes)
    (hq : Q ∈ (Ideal.span {f,g}).minimalPrimes)
    (hpx : P ≤ RingHom.ker (eval x)) (hqx : Q ≤ RingHom.ker (eval x)) :
    P = Q := by
  let M := RingHom.ker (eval x)
  have hm : M.IsPrime := RingHom.ker_isPrime _
  have hP : P.IsPrime := hp.1.1
  have hp2 := rank_height hr hP (hp.1.2 (Ideal.subset_span (by simp)))
    (hp.1.2 (Ideal.subset_span (by simp))) hpx
  by_contra hne
  obtain ⟨R,hR,hRM⟩ := Ideal.exists_minimalPrimes_le (show P ⊔ Q ≤ M from sup_le hpx hqx)
  have hrp : R.IsPrime := hR.1.1
  have hPR : P < R := by
    refine lt_of_le_not_ge (le_sup_left.trans hR.1.2) ?_
    intro h
    have hqp : Q ≤ P := le_sup_right.trans (hR.1.2.trans h)
    exact hne (le_antisymm (hp.2 hq.1 hqp) hqp)
  obtain ⟨i,j,hij⟩ := (pair_minor_iff _ _).mp hr
  obtain ⟨k,l,hki,hkj,hli,hlj,hkl⟩ := free_coordinates i j
  have hminor : jac f g i j ∉ M := by
    simpa only [M,RingHom.mem_ker,jac,map_sub,map_mul,gradientAt] using hij
  have stable (r : Fin 4) : DStable (tangentDer f g i j r) R := by
    have hs := tangent_stable f g i j r
    exact stable_minimal hR hRM (stable_sup (stable_minimal hp hpx hs) (stable_minimal hq hqx hs))
  let v (r : Fin 4) : Four K := X r - C (x r)
  have vm (r : Fin 4) : v r ∈ M := by simp [M,v,RingHom.mem_ker]
  have inc : R ⊔ Ideal.span {v k} ≤ M :=
    sup_le hRM ((Ideal.span_singleton_le_iff_mem _).mpr (vm k))
  obtain ⟨S,hS,hSM⟩ := Ideal.exists_minimalPrimes_le inc
  have hsp : S.IsPrime := hS.1.1
  have hRS : R < S := by
    refine lt_of_le_not_ge (le_sup_left.trans hS.1.2) ?_
    intro e
    have hv : v k ∈ R := e (hS.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    exact hminor (tangent_coord hki hkj f g x ▸ hRM (stable k _ hv))
  have hm' : S < M := by
    refine lt_of_le_not_ge hSM ?_
    intro e
    have hs : DStable (tangentDer f g i j l) S :=
      stable_minimal hS hSM (stable_sup (stable l) (stable_span (tangent_other hki hkj hkl f g x)))
    exact hminor (tangent_coord hli hlj f g x ▸ hSM (hs _ (e (vm l))))
  have hr3 : (3 : ℕ∞) ≤ R.height :=
    (add_le_add_left hp2 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hPR)
  have hs4 : (4 : ℕ∞) ≤ S.height :=
    (add_le_add_left hr3 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hRS)
  have hm5 : (5 : ℕ∞) ≤ M.height :=
    (add_le_add_left hs4 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hm')
  exact (by norm_num : ¬(5 : ℕ∞) ≤ 4) (hm5.trans (point_height x))

end DMM.Specialize
