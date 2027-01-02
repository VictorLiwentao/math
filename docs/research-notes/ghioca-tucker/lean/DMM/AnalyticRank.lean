import DMM.AnalyticFactor

/-! Analytic conclusions for one and the same canonical Green potential on
the varying family. These are stated in local coordinates, with the curve
and surface chart inputs explicit. -/
noncomputable section
namespace DMM
open Function Set Filter Topology InnerProductSpace MeasureTheory

variable {t : Patch → ℂ} {p : Patch → Point ℂ} {K : Set Patch}

/-- The first projection and second projection of a compact surface
patch may both depend on both complex variables. -/
def greenOnPatch (h : ∀ x ∈ K, FamilyGerm t p x) : C(K,ℝ) :=
  ⟨fun x => greenValue (patchLift t p x), by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc : ContinuousAt (fun y : K => patchLift t p y.val) x :=
      (closedLift h).continuous.continuousAt
    exact (green_continuous (h x x.property).base (lift_ne (h x x.property).nz)).comp
      (f := fun y : K => patchLift t p y.val) hc⟩

variable [CompactSpace K]

theorem canonical_stage_limit (h : ∀ x ∈ K, FamilyGerm t p x) :
    Tendsto (patchStage h) atTop (𝓝 (greenOnPatch h)) := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have ht : ContinuousOn t K := fun x hx => (h x hx).dt.continuousAt.continuousWithinAt
  have hl := (canonical_rate (hc.image_of_continuousOn ht) (closed_base h)).2
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε he
  have l := (Metric.tendstoUniformlyOn_iff.mp hl) ε he
  filter_upwards [(tendsto_add_atTop_nat 1).eventually l] with n hn x
  exact hn _ (closed_live h x)

omit [CompactSpace K] in
/-- The local two-variable Green potential splits on each of the two
conic charts into a log modulus and a one-variable continuous function. -/
theorem family_local_green {x : Patch} (h : FamilyGerm t p x) :
    ∃ j : Side, Continuous (conicValue j) ∧
      DifferentiableAt ℂ (fun y => pivot j (F (t y) (p y))) x ∧
      DifferentiableAt ℂ (fun y => coord j (F (t y) (p y))) x ∧
      ∀ᶠ y in 𝓝 x, pivot j (F (t y) (p y)) ≠ 0 ∧
      5 * greenValue (patchLift t p y) =
        Real.log ‖pivot j (F (t y) (p y))‖ + conicValue j (coord j (F (t y) (p y))) := by
  obtain ⟨j,hj⟩ := germ_pivot h
  have d := quintic_diff h.dt h.dp
  have live : ∀ᶠ y in 𝓝 x, BaseFree (t y) :=
    h.dt.continuousAt.eventually (basefree_open.mem_nhds h.base)
  have cv : ContinuousAt (fun y => vector (p y)) x :=
    continuousAt_pi.mpr fun i => (vector_diff h.dp i).continuousAt
  refine ⟨j,conic_continuous h.base j,pivot_diff d j,coord_diff d hj.self_of_nhds.2,?_⟩
  filter_upwards [hj,live,cv.eventually_ne h.nz] with y hy hb hn
  exact ⟨hy.2,green_factor hb hn hy.1 hy.2⟩

/-- Vanishing for the actual limiting potential under precisely the
distributional and smooth integration identities in the manuscript. -/
theorem green_square_pairing (h : ∀ x ∈ K, FamilyGerm t p x)
    (μ : Measure K) (φ : ℕ → ℕ → K → ℂ)
    (L : C(K,ℝ) →L[ℝ] ℂ) (P : ℕ → C(K,ℝ) →L[ℝ] ℂ)
    (swap : ∀ i, L (patchStage h i) = P i (greenOnPatch h))
    (stokes : ∀ i j, P i (patchStage h j) = mixedPair t p μ (φ i j) i j) :
    L (greenOnPatch h) = 0 := by
  obtain ⟨u,hu,hs⟩ := family_distribution_test h
  have e := tendsto_nhds_unique hu (canonical_stage_limit h)
  rw [e] at hs
  exact hs μ φ L P swap stokes

/-- One holomorphically lifted compact connected projective curve in a
single fiber suffices for the lower test. The upper test allows *every*
holomorphic patch of the moving family. No current, integration or
convergence assumptions are used for these tests on the approximants. -/
theorem family_analytic_tests {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PreconnectedSpace X] {s : ℂ} (hs : BaseFree s)
    (r : X → Point ℂ) (hn : ∀ z, vector (r z) ≠ 0)
    (hc : ∀ z, onCurve s (r z)) (a : ∀ z, CurveLift (toLift ∘ r) z)
    {v w : X} (distinct : ∀ c : ℂ, toLift (r w) ≠ c • toLift (r v))
    (h : ∀ x ∈ K, FamilyGerm t p x) :
    (∃ z : X, onCurve s (r z) ∧ ¬ HarmonicAt (fun b => greenValue (s,(a z).lift b)) 0) ∧
    Tendsto (patchStage h) atTop (𝓝 (greenOnPatch h)) ∧
    ∀ (μ : Measure K) (φ : K → ℂ),
      Tendsto (fun ij : ℕ × ℕ => (1/5 : ℂ)^(ij.1+ij.2+2) *
        mixedPair t p μ φ ij.1 ij.2) atTop (𝓝 0) := by
  obtain ⟨z,hz⟩ := green_nonharmonic hs (toLift ∘ r) (fun z => lift_ne (hn z))
    a (x := v) (y := w) distinct
  exact ⟨⟨z,hc z,hz⟩, canonical_stage_limit h,(family_patch_convergence h).2⟩

end DMM
