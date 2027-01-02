import DMM.JacobianRank
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Tangent derivations preserve the minimal components through a
characteristic-zero point. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

lemma primary_denominator {R : Type*} [CommRing R] {I P : Ideal R}
    (hp : P ∈ I.minimalPrimes) {x : R} (hx : x ∈ P) :
    ∃ n : ℕ, ∃ g ∉ P, g * x^n ∈ I := by
  have hp' := hp.1.1
  let S := P.primeCompl ⊔ Submonoid.powers x
  by_contra! bad
  have h : Disjoint (I : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    intro y hy h'
    obtain ⟨g,hg,z,hz,rfl⟩ := Submonoid.mem_sup.mp h'
    obtain ⟨n,rfl⟩ := hz
    exact bad n g hg hy
  obtain ⟨Q,hq,hi,hd⟩ := I.exists_le_prime_disjoint S h
  have hq' : Q ≤ P := by
    intro g hg
    by_contra hgp
    exact Set.disjoint_left.mp hd hg ((show P.primeCompl ≤ S from le_sup_left) hgp)
  have hPQ : P ≤ Q := hp.2 ⟨hq,hi⟩ hq'
  exact Set.disjoint_left.mp hd (hPQ hx)
    ((show Submonoid.powers x ≤ S from le_sup_right) ⟨1,pow_one _⟩)

variable {K : Type*} [Field K]
abbrev FourDer (K : Type*) [Field K] := Derivation K (Four K) (Four K)
def DStable (δ : FourDer K) (I : Ideal (Four K)) : Prop :=
  ∀ p ∈ I, δ p ∈ I

lemma stable_sup {δ : FourDer K} {I J : Ideal (Four K)}
    (hi : DStable δ I) (hj : DStable δ J) : DStable δ (I ⊔ J) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hi x hx,_,hj y hy,rfl⟩

lemma stable_span {δ : FourDer K} {f : Four K} (h : δ f = 0) :
    DStable δ (Ideal.span {f}) := by
  intro p hp
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [Derivation.leibniz,h,smul_zero,add_zero,smul_eq_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem stable_minimal [CharZero K] {δ : FourDer K} {I P : Ideal (Four K)}
    {u : Fin 4 → K} (hp : P ∈ I.minimalPrimes) (hu : P ≤ RingHom.ker (eval u))
    (hs : DStable δ I) : DStable δ P := by
  intro x hx
  by_contra hn
  have ind (n : ℕ) : ∀ g : Four K, g*x^n ∈ I → g ∈ P := by
    induction n with
    | zero =>
      intro g hg
      rw [pow_zero,mul_one] at hg
      exact hp.1.2 hg
    | succ n ih =>
      intro g hg
      have e : δ (g*x^(n+1)) = (δ g*x + g*((n+1 : ℕ) : Four K)*δ x)*x^n := by
        rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,
          smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ]
        ring
      have h := hs _ hg
      rw [e] at h
      have h' : g*((n+1 : ℕ) : Four K)*δ x ∈ P :=
        (P.add_mem_iff_right (P.mul_mem_left _ hx)).mp (ih _ h)
      have hN : ((n+1 : ℕ) : Four K) ∉ P := by
        intro hN'
        have hz := hu hN'
        rw [RingHom.mem_ker,map_natCast] at hz
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hz
      exact (hp.1.1.mem_or_mem ((hp.1.1.mem_or_mem h').resolve_right hn)).resolve_right hN
  obtain ⟨n,g,hg,h⟩ := primary_denominator hp hx
  exact hg (ind n g h)

end DMM.Specialize
