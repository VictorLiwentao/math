module

public import SolvedProblems.InformationWeakAnchors

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open MeasureTheory Set Filter Real
open scoped Topology
theorem positive_log_distance {u v M : ℝ} (hu : 0<u) (hv : 0<v) (vu : v≤M) (uu : u≤M) :
    |u-v|≤M*|log u-log v| := by
  have forward {a b : ℝ} (pa : 0<a) (pb : 0<b) (ab : a≤b) (bm : b≤M) :
      b-a≤M*(log b-log a) := by
    have h:=Real.add_one_le_exp (log a-log b)
    rw [Real.exp_sub,Real.exp_log pa,Real.exp_log pb] at h
    have j:=(le_div_iff₀ pb).mp h
    have s:=mul_le_mul_of_nonneg_right bm (sub_nonneg.mpr (Real.log_le_log pa ab))
    nlinarith only [s,j]
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu h))]
    simpa only [neg_sub] using forward hu hv h vu
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv h))]
    exact forward hv hu h uu

/-- Bounds on a positive log-concave density on an interval give a uniform
Lipschitz bound on every interval a positive distance from its endpoints. -/
theorem interior_lipschitz {p : ℝ→ℝ} (d : Density p) {a b m M δ : ℝ} (hm : 0<m) (hd : 0<δ)
    (ha : m≤p a) (hb : m≤p b) (bound : ∀z,p z≤M) {x y : ℝ}
    (hx : x∈Icc (a+δ) (b-δ)) (hy : y∈Icc (a+δ) (b-δ)) :
    |p y-p x|≤M*((log M-log m)/δ)*|y-x| := by
  let K := (log M-log m)/δ
  have mM := ha.trans (bound a)
  have k0 : 0≤K := div_nonneg (sub_nonneg.mpr (Real.log_le_log hm mM)) hd.le
  have kd : K*δ=log M-log m := div_mul_cancel₀ _ hd.ne'
  have ordered {x y : ℝ} (ax : a+δ≤x) (xy : x<y) (yb : y≤b-δ) :
      |p y-p x|≤M*K*(y-x) := by
    have lax : a<x := by linarith
    have lyb : y<b := by linarith
    have ab := lax.le.trans (xy.le.trans lyb.le)
    have lower {w : ℝ} (aw : a≤w) (wb : w≤b) : m≤p w :=
      density_segment d hm ha hb (by rw [uIcc_of_le ab];exact ⟨aw,wb⟩)
    have px := hm.trans_le (lower lax.le (xy.le.trans lyb.le))
    have py := hm.trans_le (lower (lax.le.trans xy.le) lyb.le)
    let l (w : ℝ):=log (p w)
    have ul (w : ℝ) (pw : 0<p w) : l w≤log M := Real.log_le_log pw (bound _)
    have al : log m ≤ l a := Real.log_le_log hm ha
    have bl : log m ≤ l b := Real.log_le_log hm hb
    have left := d.shape.slope_anti_adjacent (hm.trans_le ha) py lax xy
    have right := d.shape.slope_anti_adjacent px (hm.trans_le hb) xy lyb
    change (l y-l x)/(y-x) ≤ (l x-l a)/(x-a) at left
    change (l b-l y)/(b-y) ≤ (l y-l x)/(y-x) at right
    have upper : (l x-l a)/(x-a)≤K := (div_le_iff₀ (sub_pos.mpr lax)).mpr (by
      nlinarith only [ul x px,al,kd,mul_nonneg k0 (show 0≤x-a-δ by linarith)])
    have low : -K≤(l b-l y)/(b-y) := (le_div_iff₀ (sub_pos.mpr lyb)).mpr (by
      nlinarith only [ul y py,bl,kd,mul_nonneg k0 (show 0≤b-y-δ by linarith)])
    have lip : |l y-l x|≤K*(y-x) := abs_le.mpr ⟨by linarith [(le_div_iff₀ (sub_pos.mpr xy)).mp (low.trans right)],
      (div_le_iff₀ (sub_pos.mpr xy)).mp (left.trans upper)⟩
    exact (positive_log_distance py px (bound x) (bound y)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left lip (hm.le.trans mM))
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact ordered hx.1 h hy.2
  · simp
  · rw [abs_sub_comm (p y),abs_of_nonpos (sub_nonpos.mpr h.le),neg_sub]
    exact ordered hy.1 h hx.2

end InformationDensityLimits
