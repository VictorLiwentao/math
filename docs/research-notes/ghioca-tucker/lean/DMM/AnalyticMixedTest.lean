import DMM.AnalyticTest
import DMM.LineStage

/-! Every smooth-stage mixed test against the actual continuous Green
potential vanishes. This is an integral over the real four-dimensional
surface patch. It uses neither a supplied integration identity nor a
hypothesis about weak convergence of products. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

def stageValue (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x : Patch) :=
  (potential (n+1) (patchLift t p x):ℂ)

def mixedTest (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (φ : Patch → ℝ) (y : Patch) :=
  (greenValue (patchLift t p y):ℂ) *
    wedgeHess (stageValue t p n) (Complex.ofReal ∘ φ) firstVec secondVec y

lemma chart_data (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∃ j : Side, ∃ c : Test, ∀ᶠ y in 𝓝 x,
    ContDiffAt ℂ 2 (target t p j) y ∧ ContDiffAt ℂ 2 c y ∧
    5 * greenValue (patchLift t p y) = (c y).re + conicValue j (target t p j y) ∧
    ∀ n : ℕ, 5 * stageValue t p n y = ((c y).re:ℂ) + (lineStage j n (target t p j y):ℂ) := by
  obtain ⟨j,_,_,_,hl⟩ := family_local_green h
  obtain ⟨hq,hz⟩ := smooth_chart ht hp j hl.self_of_nhds.1
  let q (y : Patch) := pivot j (F (t y) (p y))
  have hn : q x ≠ 0 := hl.self_of_nhds.1
  let c (y : Patch) := Complex.log (q y / q x) + Complex.log (q x)
  have sl : q x / q x ∈ slitPlane := by rw [div_self hn]; simp
  have hc : ContDiffAt ℂ 2 c x :=
    ((Complex.contDiffAt_log sl).comp x (hq.div contDiffAt_const hn)).add contDiffAt_const
  have live : ∀ᶠ y in 𝓝 x, BaseFree (t y) :=
    h.dt.continuousAt.eventually (basefree_open.mem_nhds h.base)
  have cv : ContinuousAt (fun y => vector (p y)) x := hp.continuousAt
  refine ⟨j,c,?_⟩
  filter_upwards [hz.eventually (by simp),hc.eventually (by simp),live,
    cv.eventually_ne h.nz,h.locus,hl] with y hy hd hb hne hcr e
  have hg : (c y).re = Real.log ‖q y‖ := by
    have hn' : q y ≠ 0 := e.1
    simp only [c,add_re,log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hn')
      (norm_ne_zero_iff.mpr hn),sub_add_cancel]
  refine ⟨hy,hd,by rw [hg]; exact e.2,?_⟩
  intro n
  have eq := congrArg Complex.ofReal (lineStage_eq (t := t) (p := p) (x := y) hb hne hcr j e.1 n)
  rw [hg]
  simp only [ofReal_add,ofReal_mul,ofReal_ofNat] at eq
  exact eq

/-- The local distributional mixed integral is zero, including its
limit as the smooth-stage curvature approaches the Green current.
The test may have arbitrary compact support in the resulting open
neighborhood. -/
theorem mixed_test_zero (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∃ U : Set Patch, IsOpen U ∧ x ∈ U ∧ ∀ (φ : Patch → ℝ), ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ n : ℕ, Integrable (mixedTest t p n φ) volume ∧ (∫ y, mixedTest t p n φ y) = 0) ∧
      Tendsto (fun n => ∫ y, mixedTest t p n φ y) atTop (𝓝 0) := by
  obtain ⟨j,c,hl⟩ := chart_data h ht hp
  obtain ⟨U,hsub,ho,hx⟩ := mem_nhds_iff.mp hl
  refine ⟨U,ho,hx,?_⟩
  intro φ hφ hs hφu
  have sub : tsupport (Complex.ofReal ∘ φ) ⊆ U :=
    (tsupport_comp_subset (g := Complex.ofReal) ofReal_zero φ).trans hφu
  have ha : ContDiff ℝ 2 (Complex.ofReal ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  have hb : HasCompactSupport (Complex.ofReal ∘ φ) :=
    HasCompactSupport.of_support_subset_isCompact hs
      ((subset_tsupport _).trans (tsupport_comp_subset (g := Complex.ofReal) ofReal_zero φ))
  have hz (y : Patch) (hy : y ∈ tsupport (Complex.ofReal ∘ φ)) := hsub (sub hy)
  have alln (n : ℕ) : Integrable (mixedTest t p n φ) volume ∧ (∫ y, mixedTest t p n φ y) = 0 := by
    apply actual_pair (z := target t p j) (c := c) (G := conicValue j)
      (u := stageValue t p n) (U := fun y => greenValue (patchLift t p y))
      (φ := Complex.ofReal ∘ φ) (a := firstVec) (b := secondVec)
      (V := Complex.ofReal ∘ lineStage j n)
      (fun y hy => (hz y hy).1) (fun y hy => (hz y hy).2.1) ha hb
      (fun y => conj_ofReal (φ y)) (conic_continuous h.base j) (fun y hy => (hz y hy).2.2.1)
      (Complex.ofRealCLM.contDiff.comp (lineStage_smooth j n)) (fun w => conj_ofReal _)
    intro y hy
    filter_upwards [ho.eventually_mem (sub hy)] with v hv
    exact (hsub hv).2.2.2 n
  exact ⟨alln,tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (alln n).2.symm))⟩

end DMM.BT
