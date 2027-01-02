import DMM.JacobianDerivQ

namespace DMM.Specialize
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

lemma eval_dB0 (x : Fin 4 → K) : aeval x (pderiv 0 B0) = dB0 x := by
  simp +decide only [B0,b0,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 0 2, derivative_constant 0 3, derivative_constant 0 4, derivative_constant 0 5,
    derivative_constant 0 6, derivative_constant 0 7, derivative_constant 0 8, derivative_constant 0 9,
    derivative_constant 0 10, derivative_constant 0 12, derivative_constant 0 14, derivative_constant 0
    16, derivative_constant 0 18, derivative_constant 0 20, derivative_constant 0 21, derivative_constant
    0 23, derivative_constant 0 24, derivative_constant 0 25, derivative_constant 0 26,
    derivative_constant 0 28, derivative_constant 0 32, derivative_constant 0 34, derivative_constant 0
    36, derivative_constant 0 40, derivative_constant 0 44, derivative_constant 0 46, derivative_constant
    0 47, derivative_constant 0 49, derivative_constant 0 56, derivative_constant 0 60,
    derivative_constant 0 62, derivative_constant 0 63, derivative_constant 0 64, derivative_constant 0
    80, derivative_constant 0 96, derivative_constant 0 105, derivative_constant 0 112,
    derivative_constant 0 120, derivative_constant 0 150, derivative_constant 0 160, derivative_constant 0
    242, derivative_constant 0 254, derivative_constant 0 322, derivative_constant 0 334,
    derivative_constant 0 500, derivative_constant 0 540, derivative_constant 0 696, derivative_constant 0
    784, derivative_constant 0 824, derivative_constant 0 992, derivative_constant 0 1026,
    derivative_constant 0 1232, derivative_constant 0 1248, derivative_constant 0 2304,
    derivative_constant 0 2464, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero,
    zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dB0]
  norm_num
  ring

lemma eval_dB1 (x : Fin 4 → K) : aeval x (pderiv 1 B0) = dB1 x := by
  simp +decide only [B0,b0,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 1 2, derivative_constant 1 3, derivative_constant 1 4, derivative_constant 1 5,
    derivative_constant 1 6, derivative_constant 1 7, derivative_constant 1 8, derivative_constant 1 9,
    derivative_constant 1 10, derivative_constant 1 12, derivative_constant 1 14, derivative_constant 1
    16, derivative_constant 1 18, derivative_constant 1 20, derivative_constant 1 21, derivative_constant
    1 23, derivative_constant 1 24, derivative_constant 1 25, derivative_constant 1 26,
    derivative_constant 1 28, derivative_constant 1 32, derivative_constant 1 34, derivative_constant 1
    36, derivative_constant 1 40, derivative_constant 1 44, derivative_constant 1 46, derivative_constant
    1 47, derivative_constant 1 49, derivative_constant 1 56, derivative_constant 1 60,
    derivative_constant 1 62, derivative_constant 1 63, derivative_constant 1 64, derivative_constant 1
    80, derivative_constant 1 96, derivative_constant 1 105, derivative_constant 1 112,
    derivative_constant 1 120, derivative_constant 1 150, derivative_constant 1 160, derivative_constant 1
    242, derivative_constant 1 254, derivative_constant 1 322, derivative_constant 1 334,
    derivative_constant 1 500, derivative_constant 1 540, derivative_constant 1 696, derivative_constant 1
    784, derivative_constant 1 824, derivative_constant 1 992, derivative_constant 1 1026,
    derivative_constant 1 1232, derivative_constant 1 1248, derivative_constant 1 2304,
    derivative_constant 1 2464, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero,
    zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dB1]
  norm_num
  ring

lemma eval_dB2 (x : Fin 4 → K) : aeval x (pderiv 2 B0) = dB2 x := by
  simp +decide only [B0,b0,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 2 2, derivative_constant 2 3, derivative_constant 2 4, derivative_constant 2 5,
    derivative_constant 2 6, derivative_constant 2 7, derivative_constant 2 8, derivative_constant 2 9,
    derivative_constant 2 10, derivative_constant 2 12, derivative_constant 2 14, derivative_constant 2
    16, derivative_constant 2 18, derivative_constant 2 20, derivative_constant 2 21, derivative_constant
    2 23, derivative_constant 2 24, derivative_constant 2 25, derivative_constant 2 26,
    derivative_constant 2 28, derivative_constant 2 32, derivative_constant 2 34, derivative_constant 2
    36, derivative_constant 2 40, derivative_constant 2 44, derivative_constant 2 46, derivative_constant
    2 47, derivative_constant 2 49, derivative_constant 2 56, derivative_constant 2 60,
    derivative_constant 2 62, derivative_constant 2 63, derivative_constant 2 64, derivative_constant 2
    80, derivative_constant 2 96, derivative_constant 2 105, derivative_constant 2 112,
    derivative_constant 2 120, derivative_constant 2 150, derivative_constant 2 160, derivative_constant 2
    242, derivative_constant 2 254, derivative_constant 2 322, derivative_constant 2 334,
    derivative_constant 2 500, derivative_constant 2 540, derivative_constant 2 696, derivative_constant 2
    784, derivative_constant 2 824, derivative_constant 2 992, derivative_constant 2 1026,
    derivative_constant 2 1232, derivative_constant 2 1248, derivative_constant 2 2304,
    derivative_constant 2 2464, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero,
    zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dB2]
  norm_num
  ring

lemma eval_dB3 (x : Fin 4 → K) : aeval x (pderiv 3 B0) = dB3 x := by
  simp +decide only [B0,b0,coords,map_add,map_sub,map_neg,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply,
    derivative_constant 3 2, derivative_constant 3 3, derivative_constant 3 4, derivative_constant 3 5,
    derivative_constant 3 6, derivative_constant 3 7, derivative_constant 3 8, derivative_constant 3 9,
    derivative_constant 3 10, derivative_constant 3 12, derivative_constant 3 14, derivative_constant 3
    16, derivative_constant 3 18, derivative_constant 3 20, derivative_constant 3 21, derivative_constant
    3 23, derivative_constant 3 24, derivative_constant 3 25, derivative_constant 3 26,
    derivative_constant 3 28, derivative_constant 3 32, derivative_constant 3 34, derivative_constant 3
    36, derivative_constant 3 40, derivative_constant 3 44, derivative_constant 3 46, derivative_constant
    3 47, derivative_constant 3 49, derivative_constant 3 56, derivative_constant 3 60,
    derivative_constant 3 62, derivative_constant 3 63, derivative_constant 3 64, derivative_constant 3
    80, derivative_constant 3 96, derivative_constant 3 105, derivative_constant 3 112,
    derivative_constant 3 120, derivative_constant 3 150, derivative_constant 3 160, derivative_constant 3
    242, derivative_constant 3 254, derivative_constant 3 322, derivative_constant 3 334,
    derivative_constant 3 500, derivative_constant 3 540, derivative_constant 3 696, derivative_constant 3
    784, derivative_constant 3 824, derivative_constant 3 992, derivative_constant 3 1026,
    derivative_constant 3 1232, derivative_constant 3 1248, derivative_constant 3 2304,
    derivative_constant 3 2464, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero,
    zero_sub]
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_natCast,
    map_one,map_zero,aeval_X,dB3]
  norm_num
  ring

end
end DMM.Specialize
