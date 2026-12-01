module
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace SharpBallBody
open Real Set
/-- The power mean of order −1/b; at b=0 the limiting mean is the minimum. -/
def negativeMean (b u v x y : ℝ) := if b=0 then min x y else (u*x^(-(1/b))+v*y^(-(1/b)))^(-b)
theorem mean_pos {b u v x y : ℝ} (hu : 0<u) (hv : 0<v) (hx : 0<x) (hy : 0<y) :
    0<negativeMean b u v x y := by
  unfold negativeMean;split_ifs
  · exact lt_min hx hy
  · positivity
theorem mean_mono {b u v x y x' y' : ℝ} (hb : 0≤b) (hu : 0<u) (hv : 0<v)
    (hx : 0<x) (hy : 0<y) (a : x≤x') (c : y≤y') :
    negativeMean b u v x y ≤ negativeMean b u v x' y' := by
  unfold negativeMean;split_ifs
  · exact min_le_min a c
  · have px := hx.trans_le a
    have py := hy.trans_le c
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hb)
    exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx a (neg_nonpos.mpr (one_div_nonneg.mpr hb))) hu.le)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hy c (neg_nonpos.mpr (one_div_nonneg.mpr hb))) hv.le)
theorem mean_const_smul {b u v x y c : ℝ} (hu : 0<u) (hv : 0<v) (cx : 0<c) (hx : 0<x) (hy : 0<y) :
    negativeMean b u v (c*x) (c*y)=c*negativeMean b u v x y := by
  unfold negativeMean;split_ifs with bz
  · rw [mul_min_of_nonneg _ _ cx.le]
  · rw [Real.mul_rpow cx.le hx.le,Real.mul_rpow cx.le hy.le,mul_left_comm u,mul_left_comm v,←mul_add,
        Real.mul_rpow (rpow_nonneg cx.le _) (by positivity),←Real.rpow_mul cx.le]
    simp [bz]
    all_goals try positivity

/-- The weighted inequality underlying the negative-order Borell–Brascamp–Lieb
one-dimensional change of variables, including the minimum-mean endpoint. -/
theorem mean_jacobian {b u v x y M N : ℝ} (hb : 1≤b) (hu : 0<u) (hv : 0<v) (sum : u+v=1)
    (hx : 0<x) (hy : 0<y) (mp : 0<M) (np : 0<N) :
    negativeMean (b-1) u v M N ≤ (u*(M/x)+v*(N/y))*negativeMean b u v x y := by
  let X := x^(-(1/b))
  let Y := y^(-(1/b))
  let Z := u*X+v*Y
  have bp : 0<b := zero_lt_one.trans_le hb
  have xp : 0<X := Real.rpow_pos_of_pos hx _
  have yp : 0<Y := Real.rpow_pos_of_pos hy _
  have zp : 0<Z := add_pos (mul_pos hu xp) (mul_pos hv yp)
  have invx : X^b=x⁻¹ := by rw [show X^b=x^((-(1/b))*b) by exact (Real.rpow_mul hx.le ..).symm,show (-(1/b))*b = -1 by field_simp,Real.rpow_neg_one]
  have invy : Y^b=y⁻¹ := by rw [show Y^b=y^((-(1/b))*b) by exact (Real.rpow_mul hy.le ..).symm,show (-(1/b))*b = -1 by field_simp,Real.rpow_neg_one]
  rw [negativeMean,negativeMean,if_neg bp.ne',Real.rpow_neg zp.le,←div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos zp _)]
  change (if b-1=0 then min M N else _) * Z^b ≤ _
  simp only [div_eq_mul_inv,←invx,←invy]
  rcases hb.eq_or_lt with e|lt
  · subst b;simp only [sub_self,ite_true,rpow_one]
    change min M N*(u*X+v*Y)≤u*(M*X)+v*(N*Y)
    have a := mul_le_mul_of_nonneg_right (min_le_left M N) (mul_nonneg hu.le xp.le)
    have c := mul_le_mul_of_nonneg_right (min_le_right M N) (mul_nonneg hv.le yp.le)
    linarith only [a,c]
  · let p := b-1
    let A := M^(-(1/p))
    let B := N^(-(1/p))
    let W := u*A+v*B
    have pp : 0<p := sub_pos.mpr lt
    have ap : 0<A := rpow_pos_of_pos mp _
    have bp' : 0<B := rpow_pos_of_pos np _
    have wp : 0<W := add_pos (mul_pos hu ap) (mul_pos hv bp')
    have wsum : u*A/W+v*B/W=1 := by dsimp [W];field_simp
    have J := (convexOn_rpow hb).2 (show 0≤X/A by positivity) (show 0≤Y/B by positivity)
      (show 0≤u*A/W by positivity) (show 0≤v*B/W by positivity) wsum
    simp only [smul_eq_mul] at J
    have avg : u*A/W*(X/A)+v*B/W*(Y/B)=Z/W := by dsimp [Z];field_simp
    rw [avg,Real.div_rpow zp.le wp.le,Real.div_rpow xp.le ap.le,Real.div_rpow yp.le bp'.le] at J
    have aux {T : ℝ} (tp : 0<T) : T^(-(1/p))/(T^(-(1/p)))^b=T := by
      rw [←Real.rpow_mul tp.le,←Real.rpow_sub tp,show -(1/p)-(-(1/p))*b=1 by dsimp [p];field_simp;ring,Real.rpow_one]
    have rA : A/A^b=M := aux mp
    have rB : B/B^b=N := aux np
    have w : W^(-p)*W^b=W := by rw [←rpow_add wp,show -p+b=1 by dsimp [p];ring,rpow_one]
    rw [if_neg pp.ne']
    change W^(-p)*Z^b ≤ _
    calc
      _ = W*(Z^b/W^b) := by rw [(eq_div_iff (rpow_pos_of_pos wp b).ne').mpr w];ring
      _ ≤ W*(u*A/W*(X^b/A^b)+v*B/W*(Y^b/B^b)) := mul_le_mul_of_nonneg_left J wp.le
      _ = _ := by rw [←rA,←rB];field_simp
end SharpBallBody
