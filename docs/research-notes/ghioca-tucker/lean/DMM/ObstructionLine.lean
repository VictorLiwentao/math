import DMM.EllipticSegre
import DMM.ObstructionAmbientLifts
import Mathlib.Algebra.Polynomial.BigOperators

/-! Restrict a homogeneous tuple to an affine chart of a line.
The coefficient in the top possible degree records its value at infinity. -/
namespace DMM.CM
open Polynomial
noncomputable section

def linePoly (A B : Fin 4 → ℂ) (p : Four ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i => C (A i)*X+C (B i)) p

lemma line_eval (A B : Fin 4 → ℂ) (p : Four ℂ) (x : ℂ) :
    (linePoly A B p).eval x = MvPolynomial.aeval (fun i => x*A i + B i) p := by
  have e : (Polynomial.aeval x).comp
      (MvPolynomial.aeval (fun i => C (A i)*X+C (B i))) =
      (MvPolynomial.aeval (fun i => x*A i + B i) : Four ℂ →ₐ[ℂ] ℂ) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,
      map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C]
    simp only [Algebra.algebraMap_self_apply,mul_comm]
  exact DFunLike.congr_fun e p

lemma prod_lead {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) (d : ι → ℕ)
    (h : ∀ i, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i) ih.1,ih.2]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (h i) ih.1),rfl⟩

lemma line_lead (A B : Fin 4 → ℂ) (p : Four ℂ) {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (linePoly A B p).natDegree ≤ d ∧
      (linePoly A B p).coeff d = MvPolynomial.aeval A p := by
  let w (i : Fin 4) := C (A i)*X+C (B i)
  have hd (i : Fin 4) : (w i).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
  have part (r : Fin 4 →₀ ℕ) (hr : r ∈ p.support) :
      (MvPolynomial.aeval w (MvPolynomial.monomial r (p.coeff r))).natDegree ≤ d ∧
      (MvPolynomial.aeval w (MvPolynomial.monomial r (p.coeff r))).coeff d =
        MvPolynomial.aeval A (MvPolynomial.monomial r (p.coeff r)) := by
    rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
      hp.degree_eq_sum_deg_support hr]
    simp only [Finsupp.prod,algebraMap_eq,Algebra.algebraMap_self_apply]
    obtain ⟨hl,he⟩ := prod_lead r.support (fun i => w i ^ r i) r
      (fun i => natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (r i) (hd i)))
    refine ⟨natDegree_mul_le.trans (by simpa using hl),?_⟩
    rw [coeff_C_mul,he]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have h := coeff_pow_of_natDegree_le (m := r i) (hd i)
    simpa [w] using h
  unfold linePoly
  rw [← p.support_sum_monomial_coeff,map_sum,map_sum,finsetSum_coeff]
  exact ⟨natDegree_sum_le_of_forall_le _ _ (fun r hr => (part r hr).1),
    Finset.sum_congr rfl (fun r hr => (part r hr).2)⟩

end
end DMM.CM
