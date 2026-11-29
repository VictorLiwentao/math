module

public import SolvedProblems.CorrectorSlices
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import SolvedProblems.CorrectorSeed
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section
namespace Corrector
open Polynomial
open scoped Polynomial

theorem block_to_function {n m} (B : Block (n+1) m) (hm : 0<m)
    (odd : ∀ j≤n, (n.choose j)%2=1) :
    ∃ f : Cube n → Bool, wapb f ∧ exactOrder f (m-1) := by
  obtain ⟨w,hw,ss,lead,ne,good⟩ := B
  cases w with
  | nil => simp at hw
  | cons a w =>
    simp at hw
    subst n
    let xs := a::w
    let d (j : Fin xs.length) := xs.get j
    obtain ⟨f,hf,df⟩ := realize d (fun j => ss _ (List.get_mem ..)) odd
    have poly : transform f = hom xs (1-X) (1+X) := by
      rw [transform_sum,hom_expansion]
      apply Finset.sum_congr rfl
      intro j _
      rw [df j]
      rfl
    obtain ⟨Q,e,q0⟩ := good (1-X) (1+X) (by simp [eval_sub]) (by simp [eval_add])
    have step : ((1+X)-(1-X) : ℤ[X]) = C 2*X := by norm_num; ring
    have coeff (h : ℕ) : band f h = (2:ℤ)^m * (if m≤h then Q.coeff (h-m) else 0) := by
      rw [← transform_coeff,poly,e,step,mul_pow,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    refine ⟨f,hf,?_,?_⟩
    · intro h hh
      rw [coeff,if_neg (by omega),mul_zero]
    · rw [show m-1+1=m by omega,coeff,if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,q0]
      exact mul_ne_zero (pow_ne_zero _ (by decide)) ne

theorem packet_family (r j : ℕ) (hj : j≤r) :
    Block (2^(51*r)) (51*r+j) := by
  obtain ⟨w,hw,sw,c,cp,gw⟩ := seed
  have s : Block (2^51) 52 := ⟨w,hw,sw,c,cp.ne',gw⟩
  have ordinary := power_block pair (by decide) 51
  have upgraded := power_block s (by decide) j
  have rest := power_block ordinary (by decide) (r-j)
  have all := tensor_block upgraded rest (by positivity)
  convert all using 1
  · simp only [← pow_mul,←pow_add]
    congr 1
    omega
  · omega

/-- All r+1 orders in the complete run of 51r ones are attained. -/
theorem orders_on_full_runs (r j : ℕ) (hr : 0<r) (hj : j≤r) :
    ∃ f : Cube (2^(51*r)-1) → Bool, wapb f ∧ exactOrder f (51*r+j-1) := by
  have pos : 0 < 2^(51*r) := Nat.pow_pos (by decide)
  apply block_to_function (n := 2^(51*r)-1) (m := 51*r+j) _ (by omega)
  · intro i hi; exact all_odd _ _ (by omega)
  · simpa [Nat.sub_add_cancel (by omega : 1≤2^(51*r))] using packet_family r j hj

/-- Literal failure of the conjectured order bound at n=2^51-1. -/
theorem exceeds_digit_bound :
    ∃ (n : ℕ) (f : Cube n → Bool), wapb f ∧ exactOrder f 51 ∧ (Nat.digits 2 n).sum - 1 < 51 := by
  obtain ⟨f,hf,ho⟩ := orders_on_full_runs 1 1 (by decide) (by decide)
  exact ⟨2^51-1,f,hf,ho,by decide⟩

end Corrector
