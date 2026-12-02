module

public import SolvedProblems.ShevelevPermanent
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
namespace Shevelev.Permanent
open Finset Matrix Polynomial
noncomputable section

/-- At the identity matrix the linear coefficient is exactly n, so the
polynomial divisibility modulus is sharp for every positive order. -/
theorem identity_linear_coefficient (n : ℕ) :
    ((translated (1 : Matrix (Fin n) (Fin n) ℤ[X]) X).permanent).coeff 1 = n := by
  classical
  let M := translated (1 : Matrix (Fin n) (Fin n) ℤ[X]) X
  change M.permanent.coeff 1 = n
  rw [Matrix.permanent,Polynomial.finsetSum_coeff,Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have eq : (∏ i : Fin n, M ((1 : Equiv.Perm (Fin n)) i) i) = (1+X)^n := by simp [M,translated]
    rw [eq,coeff_one_add_X_pow,Nat.choose_one_right]
  · intro σ _ hn
    have hsize := Equiv.Perm.two_le_card_support_of_ne_one hn
    have factor := Finset.prod_mul_prod_compl σ.support (fun j => M (σ j) j)
    have off : (∏ j ∈ σ.support, M (σ j) j) = (X:ℤ[X])^σ.support.card := by
      calc
        _ = ∏ j ∈ σ.support, (X : ℤ[X]) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [M,translated,Equiv.Perm.mem_support.mp hj]
        _ = _ := by simp
    rw [←factor,off,coeff_X_pow_mul',ite_eq_right (by omega)]
  · simp

end
end Shevelev.Permanent
