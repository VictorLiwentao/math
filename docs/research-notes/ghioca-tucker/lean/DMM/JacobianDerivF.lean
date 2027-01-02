import DMM.JacobianDerivQ

namespace DMM.Specialize
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

lemma eval_dF0 (x : Fin 4 → K) : aeval x (pderiv 0 Fz) = dF0 x := by
  simp only [Fz,fz,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 0 2, derivative_constant 0 3, derivative_constant 0 4, derivative_constant 0 5,
    derivative_constant 0 6, derivative_constant 0 9, derivative_constant 0 10, derivative_constant 0 12,
    derivative_constant 0 20, derivative_constant 0 24, derivative_constant 0 75, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dF0]
  norm_num
  ring

lemma eval_dFz0 (x : Fin 4 → K) : aeval x (pderiv 0 Fz) = dFz0 x := eval_dF0 x

lemma eval_dF1 (x : Fin 4 → K) : aeval x (pderiv 1 Fz) = dF1 x := by
  simp only [Fz,fz,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 1 2, derivative_constant 1 3, derivative_constant 1 4, derivative_constant 1 5,
    derivative_constant 1 6, derivative_constant 1 9, derivative_constant 1 10, derivative_constant 1 12,
    derivative_constant 1 20, derivative_constant 1 24, derivative_constant 1 75, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dF1]
  norm_num
  ring

lemma eval_dFz1 (x : Fin 4 → K) : aeval x (pderiv 1 Fz) = dFz1 x := eval_dF1 x

lemma eval_dF2 (x : Fin 4 → K) : aeval x (pderiv 2 Fz) = dF2 x := by
  simp only [Fz,fz,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 2 2, derivative_constant 2 3, derivative_constant 2 4, derivative_constant 2 5,
    derivative_constant 2 6, derivative_constant 2 9, derivative_constant 2 10, derivative_constant 2 12,
    derivative_constant 2 20, derivative_constant 2 24, derivative_constant 2 75, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dF2]
  norm_num
  ring

lemma eval_dFz2 (x : Fin 4 → K) : aeval x (pderiv 2 Fz) = dFz2 x := eval_dF2 x

lemma eval_dF3 (x : Fin 4 → K) : aeval x (pderiv 3 Fz) = dF3 x := by
  simp only [Fz,fz,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 3 2, derivative_constant 3 3, derivative_constant 3 4, derivative_constant 3 5,
    derivative_constant 3 6, derivative_constant 3 9, derivative_constant 3 10, derivative_constant 3 12,
    derivative_constant 3 20, derivative_constant 3 24, derivative_constant 3 75, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dF3]
  norm_num
  ring

lemma eval_dFz3 (x : Fin 4 → K) : aeval x (pderiv 3 Fz) = dFz3 x := eval_dF3 x

end
end DMM.Specialize
