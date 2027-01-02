import DMM.AnalyticArc
import Mathlib.Topology.MetricSpace.Perfect

/-! Quadratic contacts of a continuous potential. The logarithmic barrier
shows that the contact set has no isolated points. -/
noncomputable section
namespace DMM
open Function Set Filter Topology InnerProductSpace Metric
open scoped ComplexConjugate

def contacts (f : ℂ → ℝ) : Set ℂ :=
  {x | ∃ (h : ℂ → ℝ) (d : ℝ), HarmonicAt h x ∧ 0 < d ∧
    ∀ᶠ z in 𝓝 x, f x - h x + d * ‖z-x‖^2 ≤ f z - h z}

/-- Recenter the quadratic obstacle. Its first-order term is harmonic. -/
lemma contact_of_min {f h : ℂ → ℝ} {d : ℝ} {x y : ℂ}
    (hh : HarmonicAt h y) (hd : 0 < d)
    (hm : IsLocalMin (fun z => f z - h z - d * ‖z-x‖^2) y) :
    y ∈ contacts f := by
  let a (z : ℂ) := (z-y) * conj (y-x)
  have ha : AnalyticAt ℂ a y := by unfold a; fun_prop
  refine ⟨h + (2*d) • (fun z => (a z).re), d, hh.add ha.harmonicAt_re.const_smul, hd, ?_⟩
  filter_upwards [hm] with z hz
  change f y - h y - d * ‖y-x‖^2 ≤ f z - h z - d * ‖z-x‖^2 at hz
  have e : ‖z-x‖^2 = ‖z-y‖^2 + ‖y-x‖^2 + 2 * (a z).re := by
    rw [show z-x = (z-y)+(y-x) by abel, Complex.sq_norm, Complex.normSq_add,
      Complex.sq_norm,Complex.sq_norm]
  rw [e] at hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,show a y = 0 by simp [a],Complex.zero_re]
  linarith

lemma not_harmonic_contact {f : ℂ → ℝ} {x : ℂ} (hx : x ∈ contacts f) :
    ¬ HarmonicAt f x := by
  rintro hf
  obtain ⟨h,d,hh,hd,hm⟩ := hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((hf.sub hh).eventually.and hm)
  let R := r/2
  have hp : 0 < R := half_pos hr
  have hR : |R| < r := by rw [abs_of_pos hp]; exact half_lt_self hr
  have u : HarmonicOnNhd (f-h) (closedBall x |R|) :=
    fun _ hz => (hs (closedBall_subset_ball hR hz)).1
  have b : ∀ z ∈ sphere x |R|, (f-h) x + d * R^2 ≤ (f-h) z := by
    intro z hz
    have e : ‖z-x‖ = R := by rwa [mem_sphere,dist_eq_norm,abs_of_pos hp] at hz
    rw [← e]
    exact (hs (closedBall_subset_ball hR (sphere_subset_closedBall hz))).2
  have c := Real.circleAverage_mono (circleIntegrable_const _ x R)
    ((u.contDiffOn.continuousOn.mono sphere_subset_closedBall).circleIntegrable') b
  rw [Real.circleAverage_const,u.circleAverage_eq] at c
  linarith [mul_pos hd (sq_pos_of_pos hp)]

/-- Given a strict boundary gap on a disk, move an interior minimum off
the center by subtracting a logarithmic pole of arbitrarily small weight.
We truncate inside a much smaller disk solely to minimize a continuous
function on a compact set. -/
lemma punctured_minimum {F : ℂ → ℝ} {x : ℂ} {R m : ℝ} (hr : 0 < R) (hm : 0 < m)
    (hc : ∀ z ∈ closedBall x R, ContinuousAt F z)
    (h0 : ∀ z ∈ closedBall x R, F x ≤ F z)
    (h1 : ∀ z ∈ sphere x R, F x + m ≤ F z) :
    ∃ (y : ℂ) (e : ℝ), y ∈ ball x R ∧ y ≠ x ∧
      IsLocalMin (fun z => F z - e * Real.log ‖z-x‖) y := by
  have bh : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x R ∧ F z < F x + m := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (isOpen_ball.eventually_mem (mem_ball_self hr)).and
      ((hc x (mem_closedBall_self hr.le)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hm)))
  obtain ⟨b,⟨hb,hb'⟩,hb0⟩ := (bh.and eventually_mem_nhdsWithin).exists
  have hbn : 0 < ‖b-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb0)
  have eh : ∀ᶠ e in 𝓝[>] (0:ℝ), F b - e * Real.log ‖b-x‖ < F x + m - e * Real.log R := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    refine Eventually.mono ?_ (fun e he => sub_neg.mp he)
    apply (show ContinuousAt (fun e : ℝ => F b - e * Real.log ‖b-x‖ - (F x + m - e * Real.log R)) 0 by fun_prop).eventually
      (gt_mem_nhds (a := (0:ℝ)) (by simp [hb']))
  obtain ⟨e,he,ep⟩ := (eh.and eventually_mem_nhdsWithin).exists
  change 0 < e at ep
  let T := F b - e * Real.log ‖b-x‖
  let a := min ‖b-x‖ (Real.exp ((F x - T - 1)/e))
  have ap : 0 < a := lt_min hbn (Real.exp_pos _)
  have ab : a ≤ ‖b-x‖ := min_le_left _ _
  have ar := ab.trans_lt (show ‖b-x‖ < R by rwa [mem_ball,dist_eq_norm] at hb)
  have ha : T < F x - e * Real.log a := by
    have d := Real.log_le_log ap (show a ≤ Real.exp ((F x - T - 1)/e) by exact min_le_right _ _)
    rw [Real.log_exp, le_div_iff₀ ep] at d
    linarith
  let G (z : ℂ) := F z - e * Real.log (max a ‖z-x‖)
  have cg : ContinuousOn G (closedBall x R) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact (hc z hz).sub (continuousAt_const.mul
      ((continuousAt_const.max (continuousAt_id.sub continuousAt_const).norm).log
        (ne_of_gt (lt_max_of_lt_left ap))))
  obtain ⟨y,hy,hy'⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x,mem_closedBall_self hr.le⟩ cg
  have by' : G y ≤ T := by
    have E : G b = T := by unfold G T; rw [max_eq_right ab]
    exact (hy' (ball_subset_closedBall hb)).trans_eq E
  have yn : a < ‖y-x‖ := by
    by_contra! bad
    unfold G at by'
    rw [max_eq_left bad] at by'
    linarith [h0 y hy]
  have yb : y ∈ ball x R := by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro bad
    have u := h1 y (mem_sphere.mpr bad)
    rw [dist_eq_norm] at bad
    unfold G at by'
    rw [bad,max_eq_right ar.le] at by'
    exact (not_lt_of_ge (by linarith : F x + m - e * Real.log R ≤ T)) he
  refine ⟨y,e,yb,sub_ne_zero.mp (norm_pos_iff.mp (ap.trans yn)),?_⟩
  have ny : ∀ᶠ z in 𝓝 y, a < ‖z-x‖ :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (lt_mem_nhds yn)
  filter_upwards [isOpen_ball.eventually_mem yb,ny] with z hz hn
  have l : G y ≤ G z := hy' (ball_subset_closedBall hz)
  unfold G at l
  rw [max_eq_right yn.le,max_eq_right hn.le] at l
  exact l

end DMM
