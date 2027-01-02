import DMM.ObstructionAmbientIdeals
import Mathlib.RingTheory.Ideal.GoingUp

/-! A finite endomorphism of a Noetherian domain is injective.
Repeated contraction of the zero ideal would otherwise give an
infinite strictly ascending chain of primes by incomparability. -/
namespace DMM
noncomputable section

theorem strict_comap {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : φ.Finite) {I J : Ideal B} [I.IsPrime] (lt : I < J) :
    I.comap φ < J.comap φ := by
  let : Algebra A B := φ.toAlgebra
  let : Module.Finite A B := hφ
  exact Ideal.IsIntegral.under_lt_under lt

theorem finite_endo_injective {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (φ : A →+* A) (hf : φ.Finite) : Function.Injective φ := by
  let T : ℕ → Ideal A := fun n => (Ideal.comap φ)^[n] ⊥
  have suc (n : ℕ) : T (n+1) = (T n).comap φ := Function.iterate_succ_apply' _ _ _
  have prime (n : ℕ) : (T n).IsPrime := by
    induction n with
    | zero => exact Ideal.isPrime_bot
    | succ n ih =>
      rw [suc]
      exact Ideal.comap_isPrime φ _
  suffices h : T 1 = ⊥ by
    intro x y he
    have hs : x - y ∈ T 1 := by
      change φ (x - y) ∈ (⊥ : Ideal A)
      rw [map_sub,he,sub_self]
      exact Ideal.zero_mem _
    rw [h,Ideal.mem_bot] at hs
    exact sub_eq_zero.mp hs
  by_contra h
  have staircase (n : ℕ) : T n < T (n+1) := by
    induction n with
    | zero => exact bot_lt_iff_ne_bot.mpr h
    | succ n ih =>
      have lt := strict_comap hf ih
      rw [← suc n,← suc (n+1)] at lt
      exact lt
  let V : ℕ →o Ideal A := ⟨T,monotone_nat_of_le_succ (fun n => (staircase n).le)⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) V
  exact (staircase n).ne (hn _ (Nat.le_succ _))

theorem finite_injective {K : Type*} [Field K] (φ : Four K →ₐ[K] Four K)
    (hf : φ.toRingHom.Finite) : Function.Injective φ :=
  finite_endo_injective φ.toRingHom hf

end
end DMM
