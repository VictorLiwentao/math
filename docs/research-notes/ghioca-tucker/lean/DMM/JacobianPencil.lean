import DMM.Pencil
import Mathlib.Tactic.FieldSimp

/-! Linear systems of homogeneous equations of possibly different degrees.
A common zero in a nonzero fiber produces an eigenvalue of a single
finite-dimensional operator over the field of definition. -/
noncomputable section
namespace DMM.Pencil
universe u
open MvPolynomial Module

variable {k : Type*} [Field k] {σ ι : Type*} [Finite σ]

lemma pencil_degree {F : ι → MvPolynomial σ k}
    (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (good : ∀ x : σ → L, (∀ i, aeval x (F i) = 0) → x = 0) :
    ∃ d : ℕ, ∀ e ≥ d, ∀ h : MvPolynomial σ k, h.IsHomogeneous e →
      h ∈ Ideal.span (Set.range F) := by
  have hle : idealOfVars σ k ≤ (Ideal.span (Set.range F)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    intro x hx
    have eq := good x (fun j => hx (F j) (Ideal.subset_span ⟨j,rfl⟩))
    rw [aeval_X,eq]
    rfl
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Submodule.fg_def.mpr ⟨Set.range X, Set.finite_range _,rfl⟩)
  refine ⟨d,fun e he h hh => hd ((mem_pow_idealOfVars_iff _ _).mpr ?_)⟩
  intro a ha
  rw [Finsupp.degree_eq_weight_one]
  exact he.trans_eq (hh (mem_support_iff.mp ha)).symm

variable [Fintype ι]

omit [Finite σ] in
lemma pencil_decomposition {d : ℕ} (F : ι → MvPolynomial σ k)
    {m : ι → ℕ} (hf : ∀ i, (F i).IsHomogeneous (m i)) (hd : ∀ i, m i ≤ d)
    (span : ∀ h : MvPolynomial σ k, h.IsHomogeneous d → h ∈ Ideal.span (Set.range F))
    (h : homogeneousSubmodule σ k d) :
    ∃ u : ι → MvPolynomial σ k, (∀ i, (u i).IsHomogeneous (d - m i)) ∧
      ∑ i, u i * F i = h.val := by
  classical
  have hh : h.val.IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp h.2
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (span _ hh)
  refine ⟨fun i => homogeneousComponent (d-m i) (a i),fun i => homogeneousComponent_isHomogeneous _ _,?_⟩
  have e := congrArg (homogeneousComponent d) ha
  rw [map_sum,homogeneousComponent_eq_self hh] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  have hi := component_product (a i) (F i) (hf i) (d-m i)
  rwa [Nat.sub_add_cancel (hd i),eq_comm] at hi

set_option maxHeartbeats 900000 in
theorem linear_pencil_bound (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (F G : ι → MvPolynomial σ k) {m : ι → ℕ}
    (hF : ∀ i, (F i).IsHomogeneous (m i)) (hG : ∀ i, (G i).IsHomogeneous (m i))
    (good : ∀ x : σ → L, (∀ i, aeval x (F i) = 0) → x = 0) :
    ∃ p : Polynomial k, p ≠ 0 ∧ ∀ (E : Type u) [Field E] [Algebra k E],
      ∀ t : E, ∀ x : σ → E, x ≠ 0 →
      (∀ i, aeval x (F i) + t * aeval x (G i) = 0) →
      Polynomial.aeval (-t⁻¹) p = 0 := by
  classical
  obtain ⟨n,h⟩ := pencil_degree L good
  let d := n + ∑ i, m i
  have hd : ∀ i, m i ≤ d := fun i =>
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  let B := Module.Free.chooseBasis k (homogeneousSubmodule σ k d)
  choose u hu ha using fun j => pencil_decomposition F hF hd (h d (Nat.le_add_right _ _)) (B j)
  have hg (j : _) : (∑ i, u j i * G i).IsHomogeneous d := by
    rw [← mem_homogeneousSubmodule]
    apply Submodule.sum_mem
    intro i _
    apply (mem_homogeneousSubmodule _ _).mpr
    exact (Nat.sub_add_cancel (hd i)) ▸ ((hu j i).mul (hG i))
  let T : Module.End k (homogeneousSubmodule σ k d) :=
    B.constr k (fun j => ⟨∑ i, u j i * G i,hg j⟩)
  let _ := Module.Finite.of_fg (homogeneousSubmodule_fg σ k d)
  refine ⟨minpoly k T,minpoly.ne_zero (Algebra.IsIntegral.isIntegral T),?_⟩
  intro E _ _ t x hx bad
  have ht : t ≠ 0 := by
    rintro rfl
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    change x j ≠ 0 at hj
    let v : homogeneousSubmodule σ k d := ⟨X j ^ d,isHomogeneous_X_pow j d⟩
    obtain ⟨a,_,eq⟩ := pencil_decomposition F hF hd (h d (Nat.le_add_right _ _)) v
    have e := congrArg (aeval x) eq
    rw [map_sum,Finset.sum_eq_zero] at e
    · change (0:E) = aeval x ((X j : MvPolynomial σ k)^d) at e
      rw [map_pow,aeval_X] at e
      exact pow_ne_zero d hj e.symm
    · intro i _
      have hi : aeval x (F i) = 0 := by simpa using bad i
      rw [map_mul,hi,mul_zero]
  let ev := (aeval (R := k) x).toLinearMap.comp (homogeneousSubmodule σ k d).subtype
  have rel : ev.comp T = (-t⁻¹) • ev := by
    apply B.ext
    intro j
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,T,Basis.constr_basis]
    change aeval x (∑ i, u j i * G i) = -t⁻¹ * aeval x (B j).val
    rw [← ha j,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_mul,eq_neg_of_add_eq_zero_left (bad i)]
    field_simp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  let v : homogeneousSubmodule σ k d := ⟨X j ^ d,isHomogeneous_X_pow j d⟩
  apply root_of_intertwiner T ev _ _ v
  · change aeval x ((X j : MvPolynomial σ k)^d) ≠ 0
    rw [map_pow,aeval_X]
    exact pow_ne_zero d hj
  · exact fun w => DFunLike.congr_fun rel w

end DMM.Pencil
