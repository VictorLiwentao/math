import DMM.AnalyticDistribution

/-! The first Green current has a nonzero distributional test on an
actual holomorphic arc in every base-free fiber. The test can be supported
in an arbitrarily small neighborhood on the arc. -/
noncomputable section
namespace DMM
open Filter Topology Set Function MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian IntermediateField

lemma scaled_contact {f g b : ℂ → ℝ} {x : ℂ} (hx : x ∈ contacts f)
    (hb : HarmonicAt b x) (he : ∀ᶠ z in 𝓝 x, 5 * g z = b z + f z) :
    x ∈ contacts g := by
  obtain ⟨h,d,hh,hd,hm⟩ := hx
  refine ⟨(1/5 : ℝ) • (h+b),d/5,(hh.add hb).const_smul,by positivity,?_⟩
  filter_upwards [he,hm] with z hz h
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  linarith [he.self_of_nhds]

theorem residual_distributional_test {s : ℂ} (hs : BaseFree s) :
    ∃ (u : ℂ) (p : ℂ → Point ℂ) (U : Set ℂ), Transcendental ℚ⟮s⟯ u ∧
      IsOpen U ∧ u ∈ U ∧
      (∀ z ∈ U, DiffLift p z ∧ vector (p z) ≠ 0 ∧ onCurve s (p z) ∧
        pivot .W (F s (p z)) ≠ 0 ∧ coord .W (F s (p z)) = z) ∧
      ∀ V ∈ 𝓝 u, ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ U ∩ V ∧ (∫ z, greenValue (s,toLift (p z)) * Δ φ z) ≠ 0 := by
  let : Countable ℚ⟮s⟯ := countable_adjoin_parameter s
  obtain ⟨u,hu,hn⟩ := conic_contact_transcendental ℚ⟮s⟯
  obtain ⟨p,hp⟩ := diagonal_local_section hs hu
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp hp
  refine ⟨u,p,U,hu,ho,h0,fun _ hz => hU hz,?_⟩
  intro V hV
  obtain ⟨V',hV',ho',h0'⟩ := mem_nhds_iff.mp hV
  obtain ⟨x,hx,hm⟩ := mem_closure_iff.mp hn (U ∩ V') (ho.inter ho') ⟨h0,h0'⟩
  have n := ho.eventually_mem hx.1
  let b (z : ℂ) := pivot .W (F s (p z))
  have hb : AnalyticAt ℂ b x := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [n] with z hz
    exact pivot_diff (quintic_diff (t := fun _ => s) (differentiableAt_const s) (hU hz).1) .W
  have hg : x ∈ contacts (fun z => greenValue (s,toLift (p z))) := by
    apply scaled_contact hm (hb.harmonicAt_log_norm (hU hx.1).2.2.2.1)
    filter_upwards [n] with z hz
    obtain ⟨_,hv,hc,hw,e⟩ := hU hz
    rw [green_factor hs hv hc hw,e]
  apply distributional_contact hg _ (inter_mem (ho.mem_nhds hx.1)
    (mem_of_superset (ho'.mem_nhds hx.2) hV'))
  filter_upwards [n] with z hz
  have cv : ContinuousAt (fun w => vector (p w)) z :=
    continuousAt_pi.mpr fun i => (vector_diff (hU hz).1 i).continuousAt
  apply (green_continuous hs (lift_ne (hU hz).2.1)).comp (f := fun w => (s,toLift (p w)))
  exact continuousAt_const.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℂ)).continuousAt.comp cv)

end DMM
