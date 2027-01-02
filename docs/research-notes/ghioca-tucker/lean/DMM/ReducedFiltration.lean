import DMM.RegularPrimeTangent
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.LinearCombination

/-! A radial derivation modulo the two equations detects each graded
piece at the point. Krull intersection then supplies a single denominator. -/
namespace DMM.Specialize
noncomputable section
open MvPolynomial
variable {R : Type*} [CommRing R] {I M : Ideal R}

lemma product_mod {a b : R} {m n : ℕ}
    (ha : a ∈ M^m) (hb : b ∈ I ⊔ M^n) :
    a*b ∈ I ⊔ M^(m+n) := by
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hb
  rw [mul_add,pow_add]
  exact Submodule.mem_sup.mpr ⟨_,I.mul_mem_left _ hc,_,Ideal.mul_mem_mul ha hd,rfl⟩

lemma denominator [IsNoetherianRing R] (hm : M ≠ ⊤) {a : R}
    (h : ∀ n : ℕ, a ∈ I ⊔ M^n) : ∃ b ∉ M, b*a ∈ I := by
  have mem : Ideal.Quotient.mk I a ∈
      (⨅ n : ℕ, M^n • (⊤ : Submodule R (R ⧸ I))) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (h n)
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,zero_add]
    simpa only [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,mul_one] using
      (Submodule.smul_mem_smul hv (show (1 : R ⧸ I) ∈ (⊤ : Submodule R (R ⧸ I)) from Submodule.mem_top))
  obtain ⟨b,e⟩ := (M.mem_iInf_smul_pow_eq_bot_iff _).mp mem
  refine ⟨1-b.val,fun h' => hm ((Ideal.eq_top_iff_one M).mpr
    (by simpa using M.add_mem h' b.property)),?_⟩
  rw [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,← map_mul] at e
  rw [sub_mul,one_mul]
  exact Ideal.Quotient.eq.mp e.symm

variable {K : Type*} [Field K]

lemma graded_euler {I M : Ideal (Four K)} {δ : FourDer K} {d : Four K}
    (h : ∀ a ∈ M, δ a - d*a ∈ I ⊔ M^2)
    (n : ℕ) (hn : n ≠ 0) : ∀ a ∈ M^n, δ a - n*d*a ∈ I ⊔ M^(n+1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      simpa using h
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.smul_induction_on (p := fun z => δ z - (↑(n+1 : ℕ) : Four K)*d*z ∈
      I ⊔ M^(n+1+1)) ha ?_ ?_
    · intro u hu v hv
      have h₁ := product_mod hu (h v hv)
      have h₂ := product_mod (M:=M) (m:=1) (a:=v) (by simpa using hv) (ih hn' u hu)
      rw [show 1+(n+1) = n+2 by omega] at h₂
      rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
      convert (I ⊔ M^(n+2)).add_mem h₁ h₂ using 1
      ring
    · intro u v hu hv
      simpa only [map_add,mul_add,add_sub_add_comm] using
        (I ⊔ M^(n+2)).add_mem hu hv

end
end DMM.Specialize
