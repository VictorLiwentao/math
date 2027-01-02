import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NormNum

/-! A valuation over 101 specializes a nonzero projective solution
of integral equations to one over a residue field. The field may be
arbitrary. No enumeration of rational points over a finite field occurs. -/
namespace DMM.Specialize
open MvPolynomial IsLocalRing
noncomputable section
universe u

lemma at101 (K : Type u) [Field K] [CharZero K] :
    ∃ V : ValuationSubring K, (101 : ResidueField V) = 0 := by
  let A := (Int.castRingHom K).range
  have ni : ¬ IsUnit (101 : A) := by
    intro h
    obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨z,hz⟩ := x.property
    change (z : K) = (x : K) at hz
    have e := congrArg A.subtype hx
    rw [map_mul,map_ofNat,map_one] at e
    change (101 : K) * (x : K) = 1 at e
    have he : (101:ℤ)*z = 1 := Int.cast_injective (α := K) (by
      push_cast
      rwa [hz])
    exact (by decide : ¬ IsUnit (101:ℤ)) (isUnit_iff_exists_inv.mpr ⟨z,he⟩)
  obtain ⟨V,_,hv⟩ := (Ideal.span {(101:A)}).image_subset_nonunits_valuationSubring
    (mt Ideal.span_singleton_eq_top.mp ni)
  have h : (101 : K) ∈ V.nonunits := hv
    ⟨101,Ideal.mem_span_singleton.mpr (dvd_refl _),map_ofNat A.subtype _⟩
  refine ⟨V,?_⟩
  rw [← map_ofNat (residue V) 101,residue_eq_zero_iff,V.valuation_lt_one_iff]
  rw [show ((101 : V) : K) = (101 : K) from map_ofNat V.toSubring.subtype 101]
  exact V.mem_nonunits_iff.mp h

lemma normalize {K : Type u} [Field K] (V : ValuationSubring K)
    (x : Fin 4 → K) (hx : x ≠ 0) :
    ∃ (c : K) (y : Fin 4 → V), c ≠ 0 ∧ (fun i => (y i : K)) = c • x ∧
      (fun i => residue V (y i)) ≠ 0 := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => V.valuation (x i))
    Finset.univ_nonempty
  choose y hy using fun i => (V.valuation_le_iff (x i) (x j)).mp (hj i (Finset.mem_univ i))
  have hn : x j ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (hy i).symm.trans (by rw [h,mul_zero]; rfl)
  refine ⟨(x j)⁻¹,y,inv_ne_zero hn,?_,?_⟩
  · funext i
    rw [Pi.smul_apply,smul_eq_mul,← hy i,mul_comm (y i : K),inv_mul_cancel_left₀ hn]
  · have one : y j = 1 := Subtype.ext (mul_right_cancel₀ hn ((hy j).trans (one_mul _).symm))
    intro h
    have e : residue V (y j) = 0 := congrFun h j
    rw [one,map_one] at e
    exact one_ne_zero e

abbrev Z := MvPolynomial (Fin 4) ℤ

lemma eval_cast {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Fin 4 → R) (p : Z) :
    f (aeval x p) = aeval (fun i => f (x i)) p := by
  rw [map_aeval,aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]

lemma scale {K : Type*} [Field K] (x : Fin 4 → K) (p : Z) {d : ℕ}
    (h : p.IsHomogeneous d) (c : K) :
    aeval (c • x) p = c^d * aeval x p := by
  change eval₂ (algebraMap ℤ K) (c • x) p = c^d * eval₂ (algebraMap ℤ K) x p
  rw [eval₂_eq,eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [h.degree_eq_sum_deg_support he,← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
  ac_rfl

def NoPoint (S : Set Z) (K : Type*) [Field K] :=
  ∀ x : Fin 4 → K, x ≠ 0 → (∀ p ∈ S, aeval x p = 0) → False

theorem lift (S : Set Z) (hom : ∀ p ∈ S, ∃ d, p.IsHomogeneous d)
    (special : ∀ (L : Type u) [Field L], (101:L) = 0 → NoPoint S L)
    (K : Type u) [Field K] [CharZero K] : NoPoint S K := by
  intro x hx h
  obtain ⟨V,hv⟩ := at101 K
  obtain ⟨c,y,_,hy,hn⟩ := normalize V x hx
  refine special _ hv _ hn ?_
  intro p hp
  rw [← eval_cast]
  suffices e : aeval y p = 0 by rw [e,map_zero]
  apply V.toSubring.subtype_injective
  rw [eval_cast,map_zero]
  obtain ⟨d,hd⟩ := hom p hp
  change aeval (fun i => (y i : K)) p = 0
  rw [hy,scale x p hd,h p hp,mul_zero]
end
end DMM.Specialize
