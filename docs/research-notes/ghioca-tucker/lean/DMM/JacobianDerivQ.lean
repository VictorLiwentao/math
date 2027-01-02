import DMM.JacobianDerivValues

namespace DMM.Specialize
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

lemma derivative_constant (i : Fin 4) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : Z) = 0 := by
  rw [← map_ofNat (C : ℤ →+* Z) n,pderiv_C]

lemma eval_dQ0 (x : Fin 4 → K) : aeval x (pderiv 0 Q) = dQ0 x := by
  simp only [Q,q,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dQ0]
  norm_num

lemma eval_dQ1 (x : Fin 4 → K) : aeval x (pderiv 1 Q) = dQ1 x := by
  simp only [Q,q,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dQ1]
  norm_num

lemma eval_dQ2 (x : Fin 4 → K) : aeval x (pderiv 2 Q) = dQ2 x := by
  simp only [Q,q,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dQ2]
  norm_num

lemma eval_dQ3 (x : Fin 4 → K) : aeval x (pderiv 3 Q) = dQ3 x := by
  simp only [Q,q,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dQ3]
  norm_num

end
end DMM.Specialize
