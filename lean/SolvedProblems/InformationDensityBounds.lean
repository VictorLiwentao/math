module

public import SolvedProblems.InformationLimitLaw
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open MeasureTheory Set Real Filter
open scoped Topology
structure Density (p : ℝ→ℝ) : Prop where
  nonneg : ∀ x,0≤p x
  integrable : Integrable p
  mass : (∫x,p x)=1
  shape : ConcaveOn ℝ {x|0<p x} (fun x=>log (p x))

variable {p : ℝ→ℝ} (d : Density p)
include d

theorem density_segment {x y c : ℝ} (hc : 0<c) (hx : c≤p x) (hy : c≤p y) {z : ℝ} (hz : z∈uIcc x y) :
    c≤p z := by
  have seg : z∈segment ℝ x y := by simpa [segment_eq_uIcc] using hz
  have px:=hc.trans_le hx
  have py:=hc.trans_le hy
  have pz : 0<p z := d.shape.1.segment_subset px py seg
  apply (Real.log_le_log_iff hc pz).mp
  exact (le_min (Real.log_le_log hc hx) (Real.log_le_log hc hy)).trans (d.shape.ge_on_segment px py seg)

theorem density_rectangle {x y c : ℝ} (hc : ∀z∈uIcc x y,c≤p z) : c*|y-x|≤1 := by
  have h:=setIntegral_ge_of_const_le_real measurableSet_uIcc (isCompact_uIcc.measure_ne_top) hc d.integrable.integrableOn
  rw [volume_real_interval] at h
  exact h.trans ((setIntegral_le_integral d.integrable (ae_of_all _ d.nonneg)).trans_eq d.mass)

theorem density_midpoint {x y : ℝ} (hx : 0<p x) (hy : 0<p y) :
    sqrt (p x*p y)≤p ((x+y)/2) := by
  have hm : 0<p ((x+y)/2) := by
    have h:=d.shape.1 hx hy (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
    change 0<p ((1/2)*x+(1/2)*y) at h
    rwa [show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring] at h
  have q:=d.shape.2 hx hy (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  simp only [smul_eq_mul] at q
  rw [show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring] at q
  apply (Real.log_le_log_iff (sqrt_pos.mpr (mul_pos hx hy)) hm).mp
  rw [Real.log_sqrt (mul_nonneg hx.le hy.le),Real.log_mul hx.ne' hy.ne']
  linarith

/-- A point of height at least m at distance at least δ from x bounds even a
potential spike at x. Integrate the lower bound along the nearer half-segment. -/
theorem density_height {x y m δ : ℝ} (hm : 0<m) (hd : 0<δ) (hy : m≤p y) (gap : δ≤|y-x|) :
    p x≤max m ((2/δ)^2/m) := by
  by_cases hx:p x≤m
  · exact hx.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  have pos:=hm.trans (lt_of_not_ge hx)
  let c:=sqrt (p x*m)
  have pc : 0<c := sqrt_pos.mpr (mul_pos pos hm)
  have cx : c≤p x := (Real.sqrt_le_iff).mpr ⟨pos.le,by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) pos.le]⟩
  have cm : c≤p ((x+y)/2) := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy pos.le)).trans (density_midpoint d pos (hm.trans_le hy))
  have rect:=density_rectangle d (x:=x) (y:=(x+y)/2) (fun z hz=>density_segment d pc cx cm hz)
  rw [show (x+y)/2-x=(y-x)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at rect
  have bound : c≤2/δ := (le_div_iff₀ hd).mpr (by nlinarith [mul_le_mul_of_nonneg_left gap pc.le])
  have square:=sq_sqrt (mul_nonneg pos.le hm.le)
  apply (le_div_iff₀ hm).mpr
  exact square.symm.le.trans (pow_le_pow_left₀ pc.le bound 2)

end InformationDensityLimits
