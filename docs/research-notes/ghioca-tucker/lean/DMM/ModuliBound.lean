import DMM.Pencil

/-! Finiteness of normalized fixed vectors for a homogeneous morphism.
On a sufficiently large space of forms, reducing w Xⱼ^m modulo
Fᵢ − Xᵢ becomes a linear endomorphism. Evaluation at any fixed vector
turns the operator into multiplication by the m-th power of its j-th
coordinate. Its minimal polynomial bounds all of those coordinates. -/
noncomputable section
namespace DMM
open MvPolynomial Module
variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

lemma normalize_fixed_operator (f : σ → MvPolynomial σ K) {d m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (m+1))
    (hs : ∀ p : MvPolynomial σ K, p.IsHomogeneous (d+(m+1)) →
      p ∈ Ideal.span (Set.range f)) (j : σ) :
    ∃ T : End K (homogeneousSubmodule σ K (d+1)),
      ∀ v : σ → K, (∀ i, aeval v (f i) = v i) →
        ∀ w : homogeneousSubmodule σ K (d+1), aeval v (T w).val = (v j)^m * aeval v w.val := by
  classical
  have lift (w : homogeneousSubmodule σ K (d+1)) :
      ∃ u : σ → homogeneousSubmodule σ K d, ∑ i, (u i).val * f i = w.val * X j ^ m := by
    have hw : w.val.IsHomogeneous (d+1) := w.property
    have hm : (w.val * X j ^ m).IsHomogeneous (d+(m+1)) := by
      rw [show d+(m+1) = d+1+m by omega]
      exact hw.mul (isHomogeneous_X_pow _ _)
    obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hs _ hm)
    refine ⟨fun i => ⟨homogeneousComponent d (u i),homogeneousComponent_isHomogeneous d _⟩,?_⟩
    have e := congrArg (homogeneousComponent (d+(m+1))) hu
    rw [map_sum,homogeneousComponent_eq_self hm] at e
    simp_rw [fun i => Pencil.component_product (u i) (f i) (hf i) d] at e
    exact e
  choose u hu using lift
  let V := homogeneousSubmodule σ K (d+1)
  let B := Module.Free.chooseBasis K V
  let image (w : V) : V := ⟨∑ i, (u w i).val * X i,
    IsHomogeneous.sum _ _ _ (fun i _ =>
      IsHomogeneous.mul (m := d) (u w i).property (isHomogeneous_X K i))⟩
  let T := B.constr K (fun i => image (B i))
  refine ⟨T,fun v hv => ?_⟩
  let ev := (aeval (R:=K) v).toLinearMap.comp V.subtype
  have e : ev.comp T = (v j ^ m) • ev := by
    apply B.ext
    intro i
    rw [LinearMap.comp_apply,show T (B i) = image (B i) from B.constr_basis _ _ _]
    change aeval v (∑ k, (u (B i) k).val * X k) = (v j)^m * aeval v (B i).val
    have e' := congrArg (aeval v) (hu (B i))
    simp only [map_sum,map_mul,map_pow,aeval_X,hv] at e' ⊢
    rw [e',mul_comm]
  exact fun w => LinearMap.congr_fun e w

theorem finite_normalized_vectors [IsAlgClosed K] (f : σ → MvPolynomial σ K) {m : ℕ}
    (hm : 0 < m) (hf : ∀ i, (f i).IsHomogeneous (m+1))
    (good : ∀ v : σ → K, (∀ i, aeval v (f i) = 0) → v = 0) :
    {v : σ → K | ∀ i, aeval v (f i) = v i}.Finite := by
  classical
  obtain ⟨d,hd⟩ := Pencil.high_degree K good
  have e (j : σ) : ∃ p : Polynomial K, p ≠ 0 ∧
      ∀ v : σ → K, (∀ i, aeval v (f i) = v i) → v ≠ 0 →
        Polynomial.aeval (v j ^ m) p = 0 := by
    obtain ⟨T,hT⟩ := normalize_fixed_operator f hf (hd _ (Nat.le_add_right d (m+1))) j
    let _ := Module.Finite.of_fg (homogeneousSubmodule_fg σ K (d+1))
    refine ⟨minpoly K T, minpoly.ne_zero (Algebra.IsIntegral.isIntegral T), fun v hv hn => ?_⟩
    let ev := (aeval (R:=K) v).toLinearMap.comp (homogeneousSubmodule σ K (d+1)).subtype
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    change v k ≠ 0 at hk
    let w : homogeneousSubmodule σ K (d+1) := ⟨X k ^ (d+1),isHomogeneous_X_pow k (d+1)⟩
    apply Pencil.root_of_intertwiner T ev _ (hT v hv) w
    change aeval v ((X k : MvPolynomial σ K)^(d+1)) ≠ 0
    rw [map_pow,aeval_X]
    exact pow_ne_zero _ hk
  choose p hp e' using e
  have finite (j : σ) : {x : K | x ^ m ∈ (p j).rootSet K}.Finite := by
    apply Set.Finite.of_finite_fibers (fun x => x^m)
    · apply ((p j).rootSet_finite K).subset
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro y _
      apply (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hm y)).subset
      intro x hx
      have hy : x^m = y := hx.2
      simp [Polynomial.IsRoot,hy]
  apply ((Set.finite_singleton (0 : σ → K)).union (Set.Finite.pi' finite)).subset
  intro v hv
  by_cases h : v = 0
  · exact Or.inl h
  · exact Or.inr (fun j => Polynomial.mem_rootSet.mpr ⟨hp j,e' j v hv h⟩)

end DMM
