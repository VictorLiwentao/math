import DMM.AnalyticConvolution

/-! Approximation on a closed disk, and the mean-value obstruction for
a mollification around a point of quadratic contact. -/
noncomputable section
namespace DMM
open Filter Topology Set Function MeasureTheory ContinuousLinearMap Metric InnerProductSpace
open scoped ContDiff Convolution Laplacian

lemma disk_mollifier {f : ℂ → ℝ} (hf : Continuous f) (x : ℂ)
    {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      support g ⊆ closedBall (0:ℂ) R ∧ ContDiff ℝ 2 (smoothAverage f g) ∧
      ∀ y ∈ closedBall x R, dist (smoothAverage f g y) (f y) ≤ ε := by
  have un := (isCompact_closedBall x (R+R)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,hu⟩ := uniformContinuousOn_iff.mp un ε he
  let r := min δ R
  have hp : 0 < r := lt_min hδ hr
  let φ : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos hp,half_lt_self hp⟩
  let μ : Measure ℂ := volume
  have hi : LocallyIntegrable f μ := hf.locallyIntegrable
  refine ⟨φ.normed μ,φ.contDiff_normed,φ.hasCompactSupport_normed,?_,?_,?_⟩
  · rw [φ.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))
  · exact (φ.hasCompactSupport_normed.contDiff_convolution_right
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip hi (φ.contDiff_normed (n := 2)))
  intro y hy
  unfold smoothAverage
  rw [convolution_flip]
  apply ContDiffBump.dist_normed_convolution_le hi.aestronglyMeasurable
  intro z hz
  obtain ⟨hδ',hr'⟩ := lt_min_iff.mp (show dist z y < min δ R from hz)
  have ym : dist y x ≤ R := mem_closedBall.mp hy
  exact (hu z (mem_closedBall.mpr ((dist_triangle z y x).trans (add_le_add hr'.le ym)))
    y (mem_closedBall.mpr (ym.trans (le_add_of_nonneg_right hr.le))) hδ').le

lemma disk_laplacian_ne {f h g : ℂ → ℝ} {x : ℂ} {R d : ℝ}
    (hr : 0 < R) (hd : 0 < d)
    (hc : ∀ z ∈ closedBall x R, HarmonicAt h z ∧ f x - h x + d * ‖z-x‖^2 ≤ f z - h z)
    (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ closedBall x R, dist (g z) (f z) ≤ d*R^2/4) :
    ∃ y ∈ ball x (R+R), Δ g y ≠ 0 := by
  by_contra! bad
  have hm : HarmonicOnNhd (g-h) (closedBall x |R|) := by
    rw [abs_of_pos hr]
    intro z hz
    have h0 : HarmonicAt g z := by
      refine ⟨hg.contDiffAt,?_⟩
      filter_upwards [isOpen_ball.eventually_mem
        (closedBall_subset_ball (lt_add_of_pos_right R hr) hz)] with y hy
      exact bad y hy
    exact h0.sub (hc z hz).1
  have b : ∀ z ∈ sphere x |R|, (g-h) x + d*R^2/2 ≤ (g-h) z := by
    rw [abs_of_pos hr]
    intro z hz
    have hc' := (hc z (sphere_subset_closedBall hz)).2
    have e : ‖z-x‖ = R := by rwa [mem_sphere,dist_eq_norm] at hz
    rw [e] at hc'
    have e0 := he x (mem_closedBall_self hr.le)
    have e1 := he z (sphere_subset_closedBall hz)
    rw [Real.dist_eq,abs_le] at e0 e1
    simp only [Pi.sub_apply]
    linarith
  have a := Real.circleAverage_mono (circleIntegrable_const _ x R)
    ((hm.contDiffOn.continuousOn.mono sphere_subset_closedBall).circleIntegrable') b
  rw [Real.circleAverage_const,hm.circleAverage_eq] at a
  linarith [mul_pos hd (sq_pos_of_pos hr)]

end DMM
