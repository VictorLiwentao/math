import DMM.JacobianRank
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The maximal ideal at an affine four-space point has height at most
four. At a regular intersection every prime through that point and
containing both equations has a length-two chain below it. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K]

lemma point_height (u : Fin 4 → K) : (RingHom.ker (eval u)).height ≤ 4 := by
  classical
  let M := RingHom.ker (eval u)
  let T : Fin 4 → Four K := fun k => X k - C (u k)
  let S := Finset.univ.image T
  have he : M = Ideal.span (S : Set (Four K)) := by
    have hm (p : Four K) : p - C (eval u p) ∈ Ideal.span (S : Set (Four K)) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add,map_add,add_sub_add_comm]
        exact Ideal.add_mem _ hp hq
      | mul_X p k hp =>
        have hk : X k - C (u k) ∈ Ideal.span (S : Set (Four K)) :=
          Ideal.subset_span (Finset.mem_image_of_mem T (Finset.mem_univ k))
        rw [map_mul,eval_X,map_mul,show p*X k-C (eval u p)*C (u k) =
          p*(X k-C (u k)) + (p-C (eval u p))*C (u k) by ring]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hk) (Ideal.mul_mem_right _ _ hp)
    apply le_antisymm
    · intro p hp
      change eval u p = 0 at hp
      simpa only [hp,map_zero,sub_zero] using hm p
    · apply Ideal.span_le.mpr
      intro y hy
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
      simp [M,T,RingHom.mem_ker]
  have hP : M.IsPrime := RingHom.ker_isPrime _
  have hmin : M ∈ (Ideal.span (S : Set (Four K))).minimalPrimes :=
    ⟨⟨hP,he.ge⟩,fun _ h _ => he.le.trans h.2⟩
  have hc : S.card ≤ 4 := (Finset.card_image_le).trans (by simp)
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    (by exact_mod_cast hc)

lemma prime_factor_mem {P : Ideal (Four K)} (hp : P.IsPrime)
    {f : Four K} (hn : f ≠ 0) (hf : f ∈ P) :
    ∃ p : Four K, Prime p ∧ p ∈ P := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hf hu)).elim
  | h₃ a b ha hb ih =>
    rcases hp.mem_or_mem hf with h|h
    · exact ⟨b,hb,h⟩
    · exact ih ha h

lemma rank_height {u : Fin 4 → K} {f g : Four K} {P : Ideal (Four K)}
    (hr : RankTwo u f g) (hp : P.IsPrime) (hf : f ∈ P) (hg : g ∈ P)
    (hu : P ≤ RingHom.ker (eval u)) : 2 ≤ P.height := by
  obtain ⟨i,j,h⟩ := (pair_minor_iff _ _).mp hr
  have hn : f ≠ 0 := by rintro rfl; simp [gradientAt] at h
  obtain ⟨p,hp',hm⟩ := prime_factor_mem hp hn hf
  have hpr : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hlt : Ideal.span {p} < P := by
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr hm) ?_
    intro he
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (he hf)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (he hg)
    have z : eval u p = 0 := hu hm
    apply h
    simp only [gradientAt,pderiv_mul,map_add,map_mul,z,zero_mul,add_zero]
    ring
  have h1 := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp'.ne_zero)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  exact (show (2:ℕ∞) = 1+1 by norm_num).le.trans ((add_le_add_left h1 1).trans h2)

end DMM.Specialize
