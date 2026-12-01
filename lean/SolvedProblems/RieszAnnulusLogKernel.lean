module
public import SolvedProblems.RieszAnnulusShell
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Real Filter MeasureTheory Set Topology

def logPrimitive (x:ℝ) := x^2*log x-x^2/2

def primitiveSlope (x:ℝ) := 2*(x*log x)

@[fun_prop] theorem primitiveSlope_continuous : Continuous primitiveSlope :=
  continuous_const.mul continuous_mul_log

theorem logPrimitive_deriv (x:ℝ) : HasDerivAt logPrimitive (primitiveSlope x) x := by
  by_cases hx:x=0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have lim : Tendsto (fun x:ℝ=>x*log x-x/2) (𝓝 0) (𝓝 (primitiveSlope 0)) := by
      have h : Continuous (fun x : ℝ=>x*log x-x/2) := continuous_mul_log.sub (continuous_id.div_const 2)
      simpa [primitiveSlope] using h.continuousAt (x:=0) |>.tendsto
    apply (lim.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x≠0 at hx
    simp [slope_def_field,logPrimitive]
    field_simp
  convert (((hasDerivAt_id x).pow 2).mul (hasDerivAt_log hx)).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
  · rfl
  · simp [primitiveSlope];field_simp;ring

theorem primitiveSlope_deriv {x:ℝ} (hx:x≠0) : HasDerivAt primitiveSlope (2*(log x+1)) x :=
  (hasDerivAt_mul_log hx).const_mul 2

def radialNumerator (z r:ℝ) := -(logPrimitive (r+z)-logPrimitive (r-z))/(4*z)

def radialNumeratorSlope (z r:ℝ) := -(primitiveSlope (r+z)-primitiveSlope (r-z))/(4*z)

/-- The logarithmic pair energy of two concentric spherical shells in three dimensions. -/
def logKernel (r z : ℝ) := radialNumerator z r/r

theorem logKernel_polar_integral {r z : ℝ} (hr:0<r) (hz:0<z) :
    logKernel r z = -(∫ t in (-1:ℝ)..1, log (r^2+z^2-2*r*z*t))/4 := by
  rw [intervalIntegral.integral_comp_sub_mul log (show 2*r*z≠0 by positivity),
    integral_log]
  rw [show r^2+z^2-2*r*z*(-1)=(r+z)^2 by ring,
    show r^2+z^2-2*r*z*1=(r-z)^2 by ring,log_pow,log_pow]
  simp only [smul_eq_mul]
  unfold logKernel radialNumerator logPrimitive
  field_simp
  ring

theorem logKernel_symm {r z:ℝ} (hr:0<r) (hz:0<z) : logKernel r z=logKernel z r := by
  rw [logKernel_polar_integral hr hz,logKernel_polar_integral hz hr]
  congr 3
  funext t
  ring_nf

theorem radialNumerator_deriv (z r:ℝ) :
    HasDerivAt (radialNumerator z) (radialNumeratorSlope z r) r := by
  let hp := (logPrimitive_deriv (r+z)).comp r ((hasDerivAt_id r).add_const z)
  let hm := (logPrimitive_deriv (r-z)).comp r ((hasDerivAt_id r).sub_const z)
  convert (hp.sub hm).neg.div_const (4*z) using 1
  · rfl
  · simp [radialNumeratorSlope]

theorem radialNumeratorSlope_deriv {z r:ℝ} (hz:0<z) (hr:0<r) (hne:r≠z) :
    HasDerivAt (radialNumeratorSlope z) (-(log (r+z)-log (r-z))/(2*z)) r := by
  let hp := (primitiveSlope_deriv (show r+z≠0 by positivity)).comp r ((hasDerivAt_id r).add_const z)
  let hm := (primitiveSlope_deriv (sub_ne_zero.mpr hne)).comp r ((hasDerivAt_id r).sub_const z)
  convert (hp.sub hm).neg.div_const (4*z) using 1
  · rfl
  · simp;field_simp;ring

def shellFlux (z r:ℝ) := r*radialNumeratorSlope z r-radialNumerator z r

theorem logKernel_deriv {r : ℝ} (hr:r≠0) (z:ℝ) :
    HasDerivAt (fun r=>logKernel r z) (shellFlux z r/r^2) r := by
  convert (radialNumerator_deriv z r).div (hasDerivAt_id r) hr using 1
  · rfl
  · simp [shellFlux];ring

theorem shellFlux_continuous (z:ℝ) : Continuous (shellFlux z) := by
  unfold shellFlux radialNumeratorSlope
  have hc : Continuous (radialNumerator z) := continuous_iff_continuousAt.mpr (fun r=>(radialNumerator_deriv z r).continuousAt)
  fun_prop (disch:=exact primitiveSlope_continuous)

theorem shellFlux_deriv {r z : ℝ} (hr:0<r) (hz:0<z) (hne:r≠z) :
    HasDerivAt (shellFlux z) (-(r^2)*shellAverage r z) r := by
  have h : shellAverage r z=(log (r+z)-log (r-z))/(2*r*z) := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [shellAverage_symm,shellAverage_log hr h,add_comm r z,
        show r-z=-(z-r) by ring,log_neg_eq_log];ring
    · exact shellAverage_log hz h
  convert ((hasDerivAt_id r).mul (radialNumeratorSlope_deriv hz hr hne)).sub (radialNumerator_deriv z r) using 1
  · rfl
  · rw [h];simp;field_simp;ring

end RieszAnnulus
