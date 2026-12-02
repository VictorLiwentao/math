module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Set MeasureTheory
/-- Spherical average of the reciprocal squared distance between radii r and z, in
three dimensions. The polar height t=cos θ has normalized area element dt/2. -/
def shellAverage (r z : ℝ) : ℝ :=
  (∫ t in (-1:ℝ)..1, 1/(r^2+z^2-2*r*z*t))/2

theorem shellAverage_symm (r z : ℝ) : shellAverage r z=shellAverage z r := by
  unfold shellAverage
  congr 2
  funext t
  ring_nf

theorem shellAverage_zero {r:ℝ} (hr:r≠0) : shellAverage r 0=1/r^2 := by
  simp [shellAverage];ring

theorem shellAverage_log {r z : ℝ} (hz : 0<z) (hzr:z<r) :
    shellAverage r z=(log (r+z)-log (r-z))/(2*r*z) := by
  have hr := hz.trans hzr
  have hp : 0<2*r*z := by positivity
  let u := fun t : ℝ => r^2+z^2-2*r*z*t
  have up (t) (ht:t∈uIcc (-1:ℝ) 1) : 0<u t := by
    rw [uIcc_of_le (by norm_num)] at ht
    dsimp [u]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hzr),mul_nonneg hp.le (sub_nonneg.mpr ht.2)]
  have der (t) (ht:t∈uIcc (-1:ℝ) 1) :
      HasDerivAt (fun w=>log (u w)/(-(2*r*z))) (1/u t) t := by
    have hd : HasDerivAt u (-(2*r*z)) t := by
      convert (hasDerivAt_const t (r^2+z^2)).sub ((hasDerivAt_id t).const_mul (2*r*z)) using 1 <;> first | rfl | ring
    convert (hd.log (up _ ht).ne').div_const (-(2*r*z)) using 1 <;> field_simp <;> ring
  have cint : ContinuousOn (fun t=>1/u t) (uIcc (-1:ℝ) 1) :=
    continuousOn_const.div (by dsimp [u];fun_prop) (fun t ht=>(up t ht).ne')
  have it := intervalIntegral.integral_eq_sub_of_hasDerivAt der cint.intervalIntegrable
  change (∫ t in (-1:ℝ)..1, 1/u t)/2=_
  rw [it,show u 1=(r-z)^2 by dsimp [u];ring,show u (-1)=(r+z)^2 by dsimp [u];ring,
    log_pow,log_pow]
  field_simp
  ring

/-- The exact positive angular expansion on either side of a charge shell, specialized
to p=2 and d=3 (the logarithmic Riesz equilibrium problem). -/
theorem hasSum_shellAverage {r z : ℝ} (hz : 0<z) (hzr:z<r) :
    HasSum (fun j : ℕ => (z/r)^(2*j)/(r^2*(2*(j:ℝ)+1))) (shellAverage r z) := by
  have hr := hz.trans hzr
  have hq : |z/r|<1 := by rw [abs_of_pos (div_pos hz hr)];exact (div_lt_one hr).2 hzr
  have h := (hasSum_log_sub_log_of_abs_lt_one hq).mul_left (1/(2*r*z))
  have hplus : 1+z/r=(r+z)/r := by field_simp
  have hminus : 1-z/r=(r-z)/r := by field_simp
  rw [hplus,hminus,log_div (by positivity) hr.ne',log_div (sub_pos.mpr hzr).ne' hr.ne'] at h
  convert h using 1
  · funext j
    rw [show (z/r)^(2*j+1)=(z/r)^(2*j)*(z/r) from pow_succ ..]
    generalize (z/r)^(2*j)=P
    field_simp [hr.ne',hz.ne']
    <;> ring
  · rw [shellAverage_log hz hzr]
    ring
end RieszAnnulus
