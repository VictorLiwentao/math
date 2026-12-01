module
public import SolvedProblems.BallExponentialDensity
public import SolvedProblems.BallAllRays
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Filter
open scoped Topology

theorem soft_ray_dom {k : ℕ} {β L : ℝ} (bp : 0<β) (hL : 1≤L) (m : ℕ)
    (q : ℝ) (v : Coordinates k) {r : ℝ} (rp : 0<r) :
    ‖rayIntegrand q (softDensity β L m) v r‖≤ exp (β*L)*(r^(q-1)*exp (-(β*‖v‖)*r)) := by
  unfold rayIntegrand
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg rp.le _) (soft_density_pos _ _ _ _).le)]
  have h := mul_le_mul_of_nonneg_left (soft_domination bp hL m (r • v)) (rpow_nonneg rp.le (q-1))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp] at h
  exact h.trans_eq (by rw [show -β*(r*‖v‖)=-(β*‖v‖)*r by ring];ring)
theorem envelope_int {k : ℕ} {β L q : ℝ} (bp : 0<β) (qp : 0<q) {v : Coordinates k} (hv : v≠0) :
    IntegrableOn (fun r : ℝ => exp (β*L)*(r^(q-1)*exp (-(β*‖v‖)*r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=q-1) (by linarith) zero_lt_one (mul_pos bp (norm_pos_iff.mpr hv))
  unfold IntegrableOn
  simpa only [Real.rpow_one] using h.const_mul (exp (β*L))

theorem soft_all_rays (k : ℕ) {β L : ℝ} (bp : 0<β) (hL : 1≤L) (m : ℕ) : finitePositiveRays (@softDensity k β L m) := by
  intro q qp v hv
  have intg : IntegrableOn (rayIntegrand q (softDensity β L m) v) (Ioi 0) :=
    (envelope_int (L:=L) bp qp hv).mono' (by apply Measurable.aestronglyMeasurable;exact ((measurable_id.pow_const _).mul ((soft_density_cont β L m).measurable.comp (by fun_prop))))
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr;exact soft_ray_dom bp hL m q v hr)
  have pos (r : ℝ) (hr : 0<r) : 0<rayIntegrand q (softDensity β L m) v r :=
    mul_pos (rpow_pos_of_pos hr _) (soft_density_pos _ _ _ _)
  refine ⟨intg,(setIntegral_pos_iff_support_of_nonneg_ae ?_ intg).mpr ?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact (pos _ hr).le
  · exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a:=(0:ℝ)))).trans_le (measure_mono (fun r hr => ⟨(pos _ hr).ne',hr⟩))

theorem soft_density_limit {k : ℕ} {β : ℝ} (bp : 0<β) (L : ℝ) (x : Coordinates k) :
    Tendsto (fun m : ℕ => softDensity β L m x) atTop (𝓝 (boxDensity β L x)) := by
  by_cases hx : x∈box k L
  · simpa only [softDensity,softPotential,(barriers_zero L x).mpr hx,mul_zero,add_zero,
      boxDensity,indicator_of_mem hx,rawPotential] using (tendsto_const_nhds (f:=atTop) (x:=(rawPotential x)^(-β)))
  · have pos := lt_of_le_of_ne (barriers_nonneg L x) (Ne.symm (mt (barriers_zero L x).mp hx))
    have lim : Tendsto (fun m : ℕ => softPotential L m x) atTop atTop := by
      exact tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_mul_const pos)
    rw [boxDensity,indicator_of_notMem hx]
    exact (tendsto_rpow_neg_atTop bp).comp lim

theorem soft_gauge_limit {k : ℕ} {β L p : ℝ} (bp : 0<β) (hL : 1≤L) (pp : 0<p) {v : Coordinates k} (hv : v≠0) :
    Tendsto (fun m : ℕ => gauge p (softDensity β L m) v) atTop (𝓝 (gauge p (boxDensity β L) v)) := by
  have lim : Tendsto (fun m : ℕ => ∫ r in Ioi 0,rayIntegrand p (softDensity β L m) v r) atTop
      (𝓝 (∫ r in Ioi 0,rayIntegrand p (boxDensity β L) v r)) := by
    apply tendsto_integral_of_dominated_convergence (fun r : ℝ => exp (β*L)*(r^(p-1)*exp (-(β*‖v‖)*r)))
    · exact fun m => (soft_all_rays k bp hL m p pp v hv).1.aestronglyMeasurable
    · exact envelope_int bp pp hv
    · intro m;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
      exact soft_ray_dom bp hL m p v hr
    · exact ae_of_all _ fun r => (soft_density_limit bp L (r • v)).const_mul _
  have pos := (box_all_rays k β (zero_lt_one.trans_le hL) p pp v hv).2
  exact (lim.const_mul p).rpow_const (Or.inl (mul_pos pp pos).ne')

theorem soft_violation (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ R : ℝ,1≤R ∧ ∃ m : ℕ,
      gauge p (softDensity β (2*R) m) (axis k)+gauge p (softDensity β (2*R) m) (lateral k R)<
      gauge p (softDensity β (2*R) m) (axis k+lateral k R) := by
  obtain ⟨R,r,witness⟩ := compact_violation k b hp
  have bp : 0<β := by linarith
  have pp : 0<p := by linarith
  have pos : 0<R := by linarith
  have lim := @soft_gauge_limit k β (2*R) p bp (by linarith) pp
  have aa : axis k≠0 := by intro h;have := congrArg Prod.fst h;norm_num [axis] at this
  have zz : lateral k R≠0 := by intro h;have := congrArg (fun v : Coordinates k => v.2 0) h;simp [lateral,pos.ne'] at this
  have az : axis k+lateral k R≠0 := by intro h;have := congrArg Prod.fst h;norm_num [axis,lateral] at this
  exact ⟨R,r,((lim aa).add (lim zz) |>.eventually_lt (lim az) witness).exists⟩
end SharpBallBody
