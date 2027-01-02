import DMM.ReducedEuler

/-! The same filtration argument for any ideal invariant under the
tangent derivations at a regular point. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K] [CharZero K]
  {f g : Four K} {x : Fin 4 → K} {i j : Fin 4}

omit [CharZero K] in
lemma stable_projected_step {P : Ideal (Four K)} (hp : ∀ k, DStable (tangentDer f g i j k) P)
    {n : ℕ} (ih : P ≤ Ideal.span {f,g} ⊔ atIdeal x ^ n)
    (a : Four K) (ha : a ∈ P) :
    projected x f g i j a ∈ Ideal.span {f,g} ⊔ atIdeal x ^ (n+1) := by
  have h (k : Fin 4) :
      offset x k * tangentDer f g i j k a ∈ Ideal.span {f,g} ⊔ atIdeal x ^ (n+1) := by
    have h' := ih (hp k a ha)
    rw [Nat.add_comm]
    exact product_mod (m:=1) (by simpa using offset_mem x k) h'
  simp only [projected,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (h 0) (h 1)) (h 2)) (h 3)

omit [CharZero K] in
lemma cancel_unit {I : Ideal (Four K)} {n : ℕ} {a d : Four K} (ha : a ∈ atIdeal x ^ n)
    (hd : eval x d ≠ 0) (mem : d*a ∈ I ⊔ atIdeal x ^ (n+1)) :
    a ∈ I ⊔ atIdeal x ^ (n+1) := by
  let U := I ⊔ atIdeal x ^ (n+1)
  have h : (d - C (eval x d))*a ∈ U := by
    apply Submodule.mem_sup_right
    rw [pow_succ']
    exact Ideal.mul_mem_mul (rest_mem x d) ha
  have h' : C (eval x d)*a ∈ U := by
    rw [sub_mul] at h
    simpa using U.sub_mem mem h
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul] using
    U.mul_mem_left (C ((eval x d)⁻¹)) h'

lemma stable_deep {P : Ideal (Four K)} (hp : ∀ k, DStable (tangentDer f g i j k) P)
    (hf : f ∈ atIdeal x) (hg : g ∈ atIdeal x)
    (hm : P ≤ atIdeal x) (hd : eval x (jac f g i j) ≠ 0) (n : ℕ) :
    P ≤ Ideal.span {f,g} ⊔ atIdeal x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [zero_add,pow_one]
      exact hm.trans le_sup_right
    intro a ha
    let I := Ideal.span {f,g}
    let U := I ⊔ atIdeal x ^ (n+1)
    obtain ⟨r,hr,b,hb,e⟩ := Submodule.mem_sup.mp (ih ha)
    have v : projected x f g i j a ∈ U := stable_projected_step hp ih a ha
    rw [← e,map_add] at v
    have v' : projected x f g i j b ∈ U :=
      (U.add_mem_iff_right (Submodule.mem_sup_left (projected_stable x f g i j r hr))).mp v
    have z := graded_euler (projected_linear hf hg i j) n hn b hb
    have t : (n:Four K)*jac f g i j*b ∈ U := by simpa using U.sub_mem v' z
    have u : eval x ((n:Four K)*jac f g i j) ≠ 0 := by
      rw [map_mul,map_natCast]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    rw [← e]
    exact U.add_mem (Submodule.mem_sup_left hr) (cancel_unit hb u t)

end DMM.Specialize
