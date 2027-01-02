import DMM.AnalyticBranch

/-! Nonvanishing of the first Green test on every base-free fiber. The
arc is a local section of the diagonal projection. Both its existence and
its nonharmonicity are proved here, without a chart or regularity hypothesis
on the source curve. -/
noncomputable section
namespace DMM
open Set Function Filter Topology InnerProductSpace MeasureTheory
open scoped IntermediateField

theorem residual_nonharmonic {s : ℂ} (hs : BaseFree s) :
    ∃ (u : ℂ) (p : ℂ → Point ℂ), Transcendental ℚ⟮s⟯ u ∧
      (∀ᶠ z in 𝓝 u, DiffLift p z ∧ vector (p z) ≠ 0 ∧ onCurve s (p z) ∧
        pivot .W (F s (p z)) ≠ 0 ∧ coord .W (F s (p z)) = z) ∧
      ¬ HarmonicAt (fun z => greenValue (s,toLift (p z))) u := by
  let : Countable ℚ⟮s⟯ := countable_adjoin_parameter s
  obtain ⟨u,hu,hn⟩ := conic_nonharmonic_transcendental ℚ⟮s⟯
  obtain ⟨p,hp⟩ := diagonal_local_section hs hu
  refine ⟨u,p,hu,hp,?_⟩
  intro hh
  let b (z : ℂ) := pivot .W (F s (p z))
  have hb : AnalyticAt ℂ b u := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hp] with z hz
    exact pivot_diff (quintic_diff (t := fun _ => s) (differentiableAt_const s) hz.1) .W
  have hg := (hh.const_smul (c := (5:ℝ))).sub
    (hb.harmonicAt_log_norm hp.self_of_nhds.2.2.2.1)
  apply hn
  refine (harmonicAt_congr_nhds ?_).mp hg
  filter_upwards [hp] with z hz
  change 5 * greenValue (s,toLift (p z)) - Real.log ‖pivot .W (F s (p z))‖ = _
  rw [green_factor hs hz.2.1 hz.2.2.1 hz.2.2.2.1,hz.2.2.2.2,add_sub_cancel_left]

/-- The nonzero first test and the vanishing second test use exactly the
same canonical potential. The latter is taken on an arbitrary compact
patch of the moving family, including directions transverse to the fiber. -/
theorem family_rank_tests {s : ℂ} (hs : BaseFree s)
    {t : Patch → ℂ} {p : Patch → Point ℂ} {K : Set Patch} [CompactSpace K]
    (h : ∀ x ∈ K, FamilyGerm t p x) :
    (∃ (u : ℂ) (r : ℂ → Point ℂ), (∀ᶠ z in 𝓝 u, DiffLift r z ∧ vector (r z) ≠ 0 ∧
      onCurve s (r z)) ∧ ¬ HarmonicAt (fun z => greenValue (s,toLift (r z))) u) ∧
    Tendsto (patchStage h) atTop (𝓝 (greenOnPatch h)) ∧
    ∀ (μ : Measure K) (φ : K → ℂ),
      Tendsto (fun ij : ℕ × ℕ => (1/5 : ℂ)^(ij.1+ij.2+2) *
        mixedPair t p μ φ ij.1 ij.2) atTop (𝓝 0) := by
  obtain ⟨u,r,_,ha,hn⟩ := residual_nonharmonic hs
  exact ⟨⟨u,r,ha.mono (fun z h => ⟨h.1,h.2.1,h.2.2.1⟩),hn⟩,canonical_stage_limit h,
    (family_patch_convergence h).2⟩

end DMM
