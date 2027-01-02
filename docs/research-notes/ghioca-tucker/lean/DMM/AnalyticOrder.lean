import DMM.AnalyticMixedTest

/-! Pairing the Green current with a continuous weight. Its action on
smooth weights v is defined by moving the distributional derivatives
to v ddᶜφ. For every order-zero extension, the value on the continuous
Green potential follows by uniform convergence on the compact patch. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff
variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

def action (U φ v : Patch → ℝ) : ℂ :=
  ∫ y, (U y:ℂ) * wedgeHess (Complex.ofReal ∘ v) (Complex.ofReal ∘ φ) firstVec secondVec y

def ExtendsCurrent {K : Set Patch} [CompactSpace K]
    (U φ : Patch → ℝ) (L : C(K,ℝ) →L[ℝ] ℂ) : Prop :=
  ∀ (v : Patch → ℝ), (∀ y ∈ K, ContDiffAt ℝ 2 v y) →
    ∀ w : C(K,ℝ), (∀ y : K, w y = v y.val) → L w = action U φ v

lemma all_smooth (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∀ᶠ y in 𝓝 x, FamilyGerm t p y ∧
      ∀ n : ℕ, ContDiffAt ℝ 2 (fun w => potential (n+1) (patchLift t p w)) y := by
  obtain ⟨j,c,hc⟩ := chart_data h ht hp
  have live : ∀ᶠ y in 𝓝 x, BaseFree (t y) :=
    h.dt.continuousAt.eventually (basefree_open.mem_nhds h.base)
  filter_upwards [hc.eventually_nhds,live,hp.continuousAt.eventually_ne h.nz,
    h.locus.eventually_nhds,ht.eventually (by simp),hp.eventually (by simp)]
      with y hy hb hne hcr dt dp
  have dv (i : Fin 4) := (contDiffAt_pi.mp dp i).differentiableAt (by simp)
  refine ⟨⟨hb,hne,hcr,dt.differentiableAt (by simp),dv 0,dv 1,dv 2,dv 3⟩,?_⟩
  intro n
  let z := target t p j
  have hcy := hy.self_of_nhds
  have dc : ContDiffAt ℝ 2 (fun w => (c w).re) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y (hcy.2.1.restrict_scalars ℝ)
  have dh : ContDiffAt ℝ 2 (fun w => lineStage j n (z w)) y :=
    (lineStage_smooth j n).contDiffAt.comp y (hcy.1.restrict_scalars ℝ)
  apply (contDiffAt_const.mul (dc.add dh) (f := fun _ : Patch => (5:ℝ)⁻¹)).congr_of_eventuallyEq
  filter_upwards [hy] with w hw
  have eq : 5 * potential (n+1) (patchLift t p w) = (c w).re + lineStage j n (z w) := by
    apply Complex.ofReal_injective
    simp only [ofReal_mul,ofReal_add,ofReal_ofNat]
    exact hw.2.2.2 n
  change potential (n+1) (patchLift t p w) = (5:ℝ)⁻¹ * ((c w).re + lineStage j n (z w))
  rw [← eq,inv_mul_cancel_left₀ (by norm_num : (5:ℝ) ≠ 0)]

theorem order_zero_square (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∃ U : Set Patch, IsOpen U ∧ x ∈ U ∧ ∀ (K : Set Patch) [CompactSpace K], K ⊆ U →
      ∃ hK : ∀ y ∈ K, FamilyGerm t p y, ∀ (φ : Patch → ℝ), ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ K → ∀ L : C(K,ℝ) →L[ℝ] ℂ,
      ExtendsCurrent (fun y => greenValue (patchLift t p y)) φ L → L (greenOnPatch hK) = 0 := by
  obtain ⟨U,hU,hu,hzero⟩ := mixed_test_zero h ht hp
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp (all_smooth h ht hp)
  refine ⟨U ∩ V,hU.inter ho,⟨hu,hv⟩,?_⟩
  intro K _ sub
  let hK : ∀ y ∈ K, FamilyGerm t p y := fun y hy => (hV (sub hy).2).1
  refine ⟨hK,?_⟩
  intro φ hφ hs inc L he
  have ez := (hzero φ hφ hs (fun y hy => (sub (inc hy)).1)).2
  have c := (L.continuous.tendsto _).comp (canonical_stage_limit hK)
  apply tendsto_nhds_unique c
  apply ez.congr'
  apply Eventually.of_forall
  intro n
  exact (he _ (fun y hy => (hV (sub hy).2).2 n) (patchStage hK n) (fun _ => rfl)).symm

end DMM.BT
