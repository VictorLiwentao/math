import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! A homogeneous linear pencil varying in its last coordinate.
One operator on a fixed space of forms controls every bad parameter,
including parameters over extensions of the field of definition. -/
noncomputable section
namespace DMM.Pencil
open MvPolynomial Module

variable {k : Type*} [Field k] {σ : Type*} [Finite σ]

lemma high_degree {f : σ → MvPolynomial σ k}
    (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    (good : ∀ x : σ → K, (∀ i, aeval x (f i) = 0) → x = 0) :
    ∃ d : ℕ, ∀ e ≥ d, ∀ h : MvPolynomial σ k, h.IsHomogeneous e →
      h ∈ Ideal.span (Set.range f) := by
  have hle : idealOfVars σ k ≤ (Ideal.span (Set.range f)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    intro x hx
    have eq := good x (fun j => hx (f j) (Ideal.subset_span ⟨j,rfl⟩))
    rw [aeval_X,eq]
    rfl
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Submodule.fg_def.mpr ⟨Set.range X, Set.finite_range _,rfl⟩)
  refine ⟨d,fun e he h hh => hd ((mem_pow_idealOfVars_iff _ _).mpr ?_)⟩
  intro a ha
  rw [Finsupp.degree_eq_weight_one]
  exact he.trans_eq (hh (mem_support_iff.mp ha)).symm

omit [Finite σ] in
lemma component_product (p q : MvPolynomial σ k) {m : ℕ} (hq : q.IsHomogeneous m) (d : ℕ) :
    homogeneousComponent (d+m) (p*q) = homogeneousComponent d p * q := by
  rw [← sum_homogeneousComponent p]
  rw [Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi := homogeneousComponent_isHomogeneous i p
  rw [homogeneousComponent_of_mem (hi.mul hq), homogeneousComponent_of_mem hi]
  simp only [add_left_inj,ite_mul,zero_mul]

variable [Fintype σ]

omit [Finite σ] in
lemma split_forms {d m : ℕ} (F : σ → MvPolynomial σ k)
    (hf : ∀ i, (F i).IsHomogeneous m)
    (span : ∀ p : MvPolynomial σ k, p.IsHomogeneous (d+m) → p ∈ Ideal.span (Set.range F))
    (r : MvPolynomial σ k) (hr : r.IsHomogeneous m) (i : σ) :
    ∃ T : Module.End k (homogeneousSubmodule σ k d),
      ∀ (h : homogeneousSubmodule σ k d), ∃ u : σ → MvPolynomial σ k,
        u i = (T h).val ∧ ∑ j, u j * F j = h.val * r := by
  classical
  let B := Module.Free.chooseBasis k (homogeneousSubmodule σ k d)
  have lift (h : homogeneousSubmodule σ k d) :
      ∃ u : σ → homogeneousSubmodule σ k d, ∑ j, (u j).val * F j = h.val * r := by
    have hh : (h.val * r).IsHomogeneous (d+m) := ((mem_homogeneousSubmodule _ _).mp h.2).mul hr
    obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp (span _ hh)
    refine ⟨fun j => ⟨homogeneousComponent d (u j),homogeneousComponent_isHomogeneous d _⟩,?_⟩
    have e := congrArg (homogeneousComponent (d+m)) hu
    rw [map_sum,homogeneousComponent_eq_self hh] at e
    simp_rw [fun j => component_product (u j) (F j) (hf j) d] at e
    exact e
  choose u hu using lift
  let T (j : σ) := B.constr k (fun a => u (B a) j)
  refine ⟨T i,fun h => ⟨fun j => (T j h).val,rfl,?_⟩⟩
  let inc := (homogeneousSubmodule σ k d).subtype
  have eq : ∑ j, (LinearMap.mulRight k (F j)).comp (inc.comp (T j)) =
      (LinearMap.mulRight k r).comp inc := by
    apply B.ext
    intro a
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
      inc,Submodule.subtype_apply,T,Basis.constr_basis]
    exact hu _
  simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,inc,
    Submodule.subtype_apply] using LinearMap.congr_fun eq h

end DMM.Pencil

namespace DMM.Pencil
open Module
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
  [AddCommGroup V] [Module k V]

lemma intertwiner (T : End k V) (ev : V →ₗ[k] L) (c : L)
    (he : ∀ v, ev (T v) = c * ev v) (p : Polynomial k) (v : V) :
    ev (Polynomial.aeval T p v) = Polynomial.aeval c p * ev v := by
  refine p.induction_on ?_ ?_ ?_
  · intro a
    simp [Module.algebraMap_end_apply, Algebra.smul_def]
  · intro p q hp hq
    simp [hp,hq,add_mul]
  · intro n a h
    rw [mul_comm,pow_succ',mul_assoc,map_mul,Module.End.mul_apply,
        Polynomial.aeval_X,he,mul_comm (Polynomial.X^n),h]
    simp only [map_mul,Polynomial.aeval_X]
    ring

lemma root_of_intertwiner (T : End k V) (ev : V →ₗ[k] L) (c : L)
    (he : ∀ v, ev (T v) = c * ev v) (v : V) (hv : ev v ≠ 0) :
    Polynomial.aeval c (minpoly k T) = 0 := by
  have eq := intertwiner T ev c he (minpoly k T) v
  rw [minpoly.aeval,LinearMap.zero_apply,map_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right hv

end DMM.Pencil

namespace DMM.Pencil
open Module MvPolynomial
variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

/-- On the locus where all but one coordinate vanish, every degree-m
ratio with this denominator has finite range. The polynomial belongs to
the ground field even when points are over an algebraically closed extension. -/
theorem ratio_bound (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (F : σ → MvPolynomial σ k) {m : ℕ} (hF : ∀ j, (F j).IsHomogeneous m)
    (good : ∀ x : σ → L, (∀ j, aeval x (F j) = 0) → x = 0)
    (r : MvPolynomial σ k) (hr : r.IsHomogeneous m) (i : σ) :
    ∃ p : Polynomial k, p ≠ 0 ∧ ∀ x : σ → L, x ≠ 0 →
      (∀ j, j ≠ i → aeval x (F j) = 0) →
      Polynomial.aeval (aeval x r / aeval x (F i)) p = 0 := by
  classical
  obtain ⟨d,hd⟩ := high_degree L good
  obtain ⟨T,hT⟩ := split_forms (d:=d) F hF (hd _ (Nat.le_add_right _ _)) r hr i
  let _ := Module.Finite.of_fg (homogeneousSubmodule_fg σ k d)
  refine ⟨minpoly k T, minpoly.ne_zero (Algebra.IsIntegral.isIntegral T), ?_⟩
  intro x hx h
  have hn : aeval x (F i) ≠ 0 := by
    intro he
    apply hx (good x (fun j => ?_))
    by_cases hj : j = i
    · rw [hj, he]
    · exact h j hj
  let ev := (aeval (R := k) x).toLinearMap.comp (homogeneousSubmodule σ k d).subtype
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  let v : homogeneousSubmodule σ k d := ⟨X j ^ d,isHomogeneous_X_pow j d⟩
  apply root_of_intertwiner T ev _ _ v
  · change aeval x ((X j : MvPolynomial σ k)^d) ≠ 0
    rw [map_pow,aeval_X]
    exact pow_ne_zero d hj
  · intro w
    obtain ⟨u,he,hs⟩ := hT w
    have e := congrArg (aeval x) hs
    rw [map_sum, Finset.sum_eq_single i] at e
    · rw [map_mul,he,map_mul] at e
      change aeval x (T w).val = aeval x r / aeval x (F i) * aeval x w.val
      rw [div_mul_eq_mul_div,eq_div_iff hn,e,mul_comm]
    · intro j _ hj
      rw [map_mul,h j hj,mul_zero]
    · simp
end DMM.Pencil
