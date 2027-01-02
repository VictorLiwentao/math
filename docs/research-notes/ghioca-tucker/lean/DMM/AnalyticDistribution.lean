import DMM.AnalyticMollify

/-! A quadratic contact of f detects a nonzero distributional Laplacian
in every neighborhood of the contact. No differentiability of f is required. -/
noncomputable section
namespace DMM
open Filter Topology Set Function MeasureTheory Metric InnerProductSpace
open scoped ContDiff Laplacian

lemma extension_pairing {f g φ : ℂ → ℝ} (h : ∀ z ∈ tsupport φ, f z = g z) :
    (∫ z, f z * Δ φ z) = ∫ z, g z * Δ φ z := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change f z * Δ φ z = g z * Δ φ z
  by_cases hz : z ∈ tsupport φ
  · rw [h z hz]
  have e := (laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hz)).eq_of_nhds
  change Δ φ z = Δ (fun _ : ℂ => (0:ℝ)) z at e
  rw [e,laplacian_const,Pi.zero_apply,mul_zero,mul_zero]

set_option maxHeartbeats 900000 in
theorem distributional_contact {f : ℂ → ℝ} {x : ℂ} {U : Set ℂ} (hx : x ∈ contacts f)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (hu : U ∈ 𝓝 x) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      (∫ z, f z * Δ φ z) ≠ 0 := by
  obtain ⟨h,d,hh,hd,hm⟩ := hx
  obtain ⟨r,hr,hb⟩ := (nhds_basis_closedBall (x := x)).mem_iff.mp
    ((hh.eventually.and hm).and (hf.and (show ∀ᶠ z in 𝓝 x, z ∈ U from hu)))
  have fcont : ContinuousOn f (closedBall x r) :=
    fun _ hz => (hb hz).2.1.continuousWithinAt
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    (⟨_,fcont.domRestrict⟩ : C(closedBall x r,ℝ))
  have fe : ∀ z ∈ closedBall x r, F z = f z := fun z hz => DFunLike.congr_fun hF ⟨z,hz⟩
  let R := r/4
  have hp : 0 < R := by unfold R; positivity
  have hr' : R + (R+R) ≤ r := by unfold R; linarith
  have hc : ∀ z ∈ closedBall x R, HarmonicAt h z ∧
      F x - h x + d * ‖z-x‖^2 ≤ F z - h z := by
    intro z hz
    have hz' : z ∈ closedBall x r := closedBall_subset_closedBall (by linarith : R ≤ r) hz
    rw [fe _ hz',fe _ (mem_closedBall_self hr.le)]
    exact (hb hz').1
  obtain ⟨g,hg,cg,hs,ha,hε⟩ := disk_mollifier F.continuous x hp
    (by positivity : 0 < d*R^2/4)
  obtain ⟨y,hy,he⟩ := disk_laplacian_ne hp hd hc ha hε
  let φ (z : ℂ) := g (y-z)
  have hs' : support φ ⊆ closedBall x r := by
    intro z hz
    have zy := hs (show y-z ∈ support g from hz)
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at zy
    exact mem_closedBall.mpr ((dist_triangle z y x).trans ((add_le_add zy
      (mem_ball.mp hy).le).trans hr'))
  have hts : tsupport φ ⊆ closedBall x r := closure_minimal hs' isClosed_closedBall
  refine ⟨φ,by unfold φ; fun_prop,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) hs',
    fun _ hz => (hb (hts hz)).2.2,?_⟩
  rw [← extension_pairing (f := ⇑F) (fun _ hz => fe _ (hts hz))]
  rw [laplacian_smoothAverage F.continuous (hg.of_le (by simp)) cg] at he
  exact he

end DMM
