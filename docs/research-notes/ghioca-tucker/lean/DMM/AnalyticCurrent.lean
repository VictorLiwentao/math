import DMM.AnalyticAdjoint

/-! Each entry of the complex Hessian converges distributionally.
Uniform convergence on the support of a test gives a direct dominated
convergence proof, without assuming a priori bounds on the derivatives. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff
variable {t : Patch → ℂ} {p : Patch → Point ℂ}

def green (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch) : ℂ :=
  greenValue (patchLift t p x)

structure SmoothAt (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch) : Prop where
  germ : FamilyGerm t p x
  smooth : ∀ n : ℕ, ContDiffAt ℝ 2 (stageValue t p n) x

lemma green_cont {x : Patch} (h : FamilyGerm t p x) : ContinuousAt (green t p) x :=
  continuous_ofReal.continuousAt.comp
    ((green_continuous h.base (lift_ne h.nz)).comp (f := patchLift t p) (patch_continuous h))

lemma smooth_eventually {x : Patch} (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∀ᶠ y in 𝓝 x, SmoothAt t p y := by
  filter_upwards [all_smooth h ht hp] with y hy
  exact ⟨hy.1,fun n => Complex.ofRealCLM.contDiff.contDiffAt.comp y (hy.2 n)⟩

variable {g : Test}

lemma hess_support (g : Test) (a b : Patch) : tsupport (hess g a b) ⊆ tsupport g :=
  (dz_tsupport (dbar b g) a).trans (dbar_tsupport g b)

lemma smooth_limit (hf : ∀ x ∈ tsupport g, SmoothAt t p x)
    (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) (a b : Patch) :
    Tendsto (fun n => ∫ x, hess (stageValue t p n) a b x * g x)
      atTop (𝓝 (∫ x, green t p x * hess g a b x)) := by
  let K := tsupport g
  let : CompactSpace K := isCompact_iff_compactSpace.mp hs
  let hK : ∀ x ∈ K, FamilyGerm t p x := fun x hx => (hf x hx).germ
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (canonical_stage_limit hK).cauchySeq.isBounded_range
  have bound (n : ℕ) {x : Patch} (hx : x ∈ K) : ‖stageValue t p n x‖ ≤ M := by
    rw [stageValue,Complex.norm_real]
    exact (ContinuousMap.norm_coe_le_norm (patchStage hK n) ⟨x,hx⟩).trans
      (hM _ (mem_range_self n))
  have cont : Continuous (hess g a b) :=
    continuous_iff_continuousAt.mpr fun _ => hess_cont hg.contDiffAt a b
  have hc : HasCompactSupport (hess g a b) :=
    HasCompactSupport.of_support_subset_isCompact hs
      ((subset_tsupport _).trans (hess_support g a b))
  have hi (n : ℕ) : Integrable (fun x => stageValue t p n x * hess g a b x) volume :=
    local_product (fun x hx => ((hf x (hess_support g a b hx)).smooth n).continuousAt) cont hc
  have e (n : ℕ) := adjoint (fun x hx => (hf x hx).smooth n) hg hs a b
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence (fun x => M * ‖hess g a b x‖)
    (fun n => (hi n).aestronglyMeasurable)
    ((cont.integrable_of_hasCompactSupport hc).norm.const_mul _) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    by_cases hx : x ∈ tsupport g
    · exact mul_le_mul_of_nonneg_right (bound n hx) (norm_nonneg _)
    · simp [hess_zero hx]
  · apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport g
    · have hu := green_tendsto (hf x hx).germ.base (lift_ne (hf x hx).germ.nz)
      exact (continuous_ofReal.continuousAt.tendsto.comp
        (hu.comp (tendsto_add_atTop_nat 1))).mul_const _
    · simp [hess_zero hx]

end DMM.BT
