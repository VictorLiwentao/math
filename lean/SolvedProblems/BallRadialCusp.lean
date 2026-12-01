module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
def radialIntegrand (β p r : ℝ) := r^(p-1)*(1+r)^(-β)
def moment (β p R : ℝ) := p*∫ r in 0..R,radialIntegrand β p r
def value (β p R : ℝ) := (moment β p R)^(-(1/p))
theorem integrand_int {β p a b : ℝ} (hp : 1≤p) (ha : 0≤a) (hab : a≤b) : IntervalIntegrable (radialIntegrand β p) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold radialIntegrand
  apply ContinuousOn.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp)).continuousOn
  apply (continuous_const.add continuous_id).continuousOn.rpow_const
  exact fun x hx => Or.inl (by dsimp;linarith only [ha,hx.1])
theorem moment_pos {β p R : ℝ} (hp : 1≤p) (hR : 0<R) : 0<moment β p R := by
  apply mul_pos (zero_lt_one.trans_le hp)
  apply intervalIntegral.integral_pos hR
  · have h : ContinuousOn (radialIntegrand β p) (Icc 0 R) := by
      unfold radialIntegrand
      apply (Real.continuous_rpow_const (sub_nonneg.mpr hp)).continuousOn.mul
      apply (continuous_const.add continuous_id).continuousOn.rpow_const
      exact fun x hx => Or.inl (by dsimp;linarith [hx.1])
    exact h
  · exact fun x hx => mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.1] : 0≤1+x) _)
  · exact ⟨R,⟨hR.le,le_rfl⟩,mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos (by linarith : 0<1+R) _)⟩

theorem moment_growth {β p R : ℝ} (hβ : 0≤β) (hp : 1≤p) (hr : 1≤R) :
    p*3^(-β)*R^(p-β)≤moment β p (2*R)-moment β p R := by
  have rp : 0<R := zero_lt_one.trans_le hr
  have int1 := integrand_int (β:=β) hp (a:=0) le_rfl rp.le
  have int2 := integrand_int (β:=β) hp rp.le (by linarith : R≤2*R)
  have sum := intervalIntegral.integral_add_adjacent_intervals int1 int2
  let c := R^(p-1)*(3*R)^(-β)
  have pt (r : ℝ) (h : r∈Icc R (2*R)) : c≤radialIntegrand β p r := by
    apply mul_le_mul (Real.rpow_le_rpow rp.le h.1 (sub_nonneg.mpr hp))
      (Real.rpow_le_rpow_of_nonpos (by linarith [h.1]) (by linarith [h.2]) (neg_nonpos.mpr hβ)) (Real.rpow_nonneg (by positivity : 0≤3*R) _) (Real.rpow_nonneg (rp.le.trans h.1) _)
  have b := intervalIntegral.integral_mono_on (by linarith : R≤2*R) intervalIntegrable_const int2 pt
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*R-R=R by ring] at b
  have a : R*c=3^(-β)*R^(p-β) := by
    dsimp [c]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) rp.le]
    calc _ = (3:ℝ)^(-β)*(R^(1:ℝ)*R^(p-1)*R^(-β)) := by rw [Real.rpow_one];ring
         _ = _ := by rw [←Real.rpow_add rp,←Real.rpow_add rp];ring_nf
  rw [a] at b
  unfold moment
  rw [←sum]
  nlinarith only [mul_le_mul_of_nonneg_left b (zero_le_one.trans hp)]

theorem moment_upper {β p γ R : ℝ} (hβ : 0≤β) (hp : 1≤p) (hg : 0<γ) (pq : p-β≤γ) (hr : 1≤R) :
    moment β p (2*R)≤p*(1+2^γ/γ)*R^γ := by
  have rp : 0<R := zero_lt_one.trans_le hr
  have bi : (1:ℝ)≤2*R := by linarith
  have int1 := integrand_int (β:=β) hp (a:=0) le_rfl zero_le_one
  have int2 := integrand_int (β:=β) hp zero_le_one bi
  have lo := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one int1 (intervalIntegrable_const (b:=(1:ℝ)) (c:=(1:ℝ))) (fun x hx => by
    change x^(p-1)*(1+x)^(-β)≤1
    have b1 : x^(p-1)≤1 := Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hp)
    have b2 : (1+x)^(-β)≤1 := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1] : 1≤1+x) (neg_nonpos.mpr hβ)
    exact (mul_le_mul b1 b2 (Real.rpow_nonneg (by linarith [hx.1] : 0≤1+x) _) zero_le_one).trans_eq (one_mul _))
  have ci : IntervalIntegrable (fun t : ℝ => t^(γ-1)) volume 1 (2*R) :=
    (intervalIntegrable_rpow' (by linarith : -1<γ-1))
  have hi := intervalIntegral.integral_mono_on bi int2 ci (fun x hx => by
    have xp : 0<x := zero_lt_one.trans_le hx.1
    change x^(p-1)*(1+x)^(-β)≤x^(γ-1)
    calc _ ≤ x^(p-1)*x^(-β) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xp (by linarith) (neg_nonpos.mpr hβ)) (Real.rpow_nonneg xp.le _)
         _ = x^(p-1+-β) := (Real.rpow_add xp ..).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.1 (by linarith))
  rw [integral_rpow (Or.inl (by linarith : -1<γ-1)),sub_add_cancel,Real.one_rpow,Real.mul_rpow zero_le_two rp.le] at hi
  norm_num at lo
  have ub : 1≤R^γ := Real.one_le_rpow hr hg.le
  unfold moment
  rw [←intervalIntegral.integral_add_adjacent_intervals int1 int2]
  calc _ ≤ p*(1+(2^γ*R^γ-1)/γ) := mul_le_mul_of_nonneg_left (add_le_add lo hi) (zero_le_one.trans hp)
       _ ≤ _ := by
         rw [mul_assoc]
         apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hp)
         field_simp
         nlinarith only [mul_le_mul_of_nonneg_left ub hg.le,hg]

theorem inverse_tangent {q x y : ℝ} (hq : q<0) (xp : 0<x) (xy : x<y) :
    (-q)*(y-x)*y^(q-1)≤x^q-y^q := by
  let f (z : ℝ) := z^q
  let d (z : ℝ) := q*z^(q-1)
  have der (z : ℝ) (hz : z∈Icc x y) : HasDerivAt f (d z) z := Real.hasDerivAt_rpow_const (Or.inl (xp.trans_le hz.1).ne')
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f d xy (fun z hz => (der z hz).continuousAt.continuousWithinAt)
    (fun z hz => der z (Ioo_subset_Icc_self hz))
  have dec := Real.rpow_le_rpow_of_nonpos (xp.trans hz.1) hz.2.le (by linarith : q-1≤0)
  change q*z^(q-1)=(y^q-x^q)/(y-x) at h
  rw [eq_div_iff (sub_pos.mpr xy).ne'] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left dec (mul_nonneg (neg_nonneg.mpr hq.le) (sub_nonneg.mpr xy.le))]
end SharpBallBody
