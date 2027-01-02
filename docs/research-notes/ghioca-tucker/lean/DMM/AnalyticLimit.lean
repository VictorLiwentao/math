import DMM.Analytic

/-! Uniform convergence and mixed Fubini--Study products on compact
subsets of holomorphic patches. This module works with the approximants
directly and gives the separate criterion for a distributional pairing. -/
noncomputable section
namespace DMM
open Function Filter Topology MeasureTheory

def toLift (p : Point ℂ) : V4 := WithLp.toLp 2 (vector p)

def patchLift (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch) : ℂ × V4 :=
  (t x, toLift (p x))

variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

lemma lift_ne {p : Point ℂ} (hp : vector p ≠ 0) : toLift p ≠ 0 :=
  fun e => hp (congrArg WithLp.ofLp e)

lemma patch_continuous (h : FamilyGerm t p x) :
    ContinuousAt (patchLift t p) x := by
  have cv : ContinuousAt (fun y => vector (p y)) x := by
    apply continuousAt_pi.mpr
    exact fun i => (vector_diff h.dp i).continuousAt
  exact h.dt.continuousAt.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℂ)).continuousAt.comp cv)

variable {K : Set Patch} [CompactSpace K]

omit [CompactSpace K] in
def closedLift (h : ∀ x ∈ K, FamilyGerm t p x) : C(K, ℂ × V4) :=
  ⟨fun x => patchLift t p x, (show ContinuousOn (patchLift t p) K from
    fun x hx => (patch_continuous (h x hx)).continuousWithinAt).domRestrict⟩

omit [CompactSpace K] in
lemma closed_base (h : ∀ x ∈ K, FamilyGerm t p x) : ∀ a ∈ t '' K, BaseFree a := by
  rintro a ⟨x,hx,rfl⟩
  exact (h x hx).base

omit [CompactSpace K] in
lemma closed_live (h : ∀ x ∈ K, FamilyGerm t p x) : ∀ x, closedLift h x ∈ liveCone (t '' K) :=
  fun x => ⟨⟨x,x.property,rfl⟩,lift_ne (h x x.property).nz⟩

omit [CompactSpace K] in
def patchStage (h : ∀ x ∈ K, FamilyGerm t p x) :=
  stage (closed_base h) (closedLift h) (closed_live h)

/-- The parameter set is the image of the compact patch. -/
theorem patch_limit (h : ∀ x ∈ K, FamilyGerm t p x) :
    ∃ u : C(K,ℝ), Tendsto (patchStage h) atTop (𝓝 u) := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have ht : ContinuousOn t K := fun x hx => (h x hx).dt.continuousAt.continuousWithinAt
  exact stage_limit (hc.image_of_continuousOn ht) (closed_base h) (closedLift h) (closed_live h)

/-- On K the test can absorb all constant normalization factors, including
powers of 5. We use the coefficient of the wedge product of the two pullbacks.
The exponent for a stage indexed by i is i+1. -/
def mixedPair (t : Patch → ℂ) (p : Patch → Point ℂ) (μ : Measure K)
    (test : K → ℂ) (i j : ℕ) : ℂ :=
  ∫ x, test x * mixed (localFS t p i x) (localFS t p j x)
      (localD t p i x) (localD t p j x) ∂μ

omit [CompactSpace K] in
theorem mixedPair_zero (h : ∀ x ∈ K, FamilyGerm t p x) (μ : Measure K)
    (test : K → ℂ) (i j : ℕ) : mixedPair t p μ test i j = 0 := by
  have hz (x : K) := mixed_family_zero (h x x.property) i j
  unfold mixedPair
  simp only [hz,mul_zero,integral_zero]

/-- Uniform convergence of the potentials in C(K) and weak vanishing of
all the normalized mixed products on the same patch. No Stokes, weak
convergence or complex Monge--Ampère hypotheses are used here. -/
theorem family_patch_convergence (h : ∀ x ∈ K, FamilyGerm t p x) :
    (∃ u : C(K,ℝ), Tendsto (patchStage h) atTop (𝓝 u)) ∧
    ∀ (μ : Measure K) (φ : K → ℂ),
      Tendsto (fun ij : ℕ × ℕ => (1/5 : ℂ)^(ij.1+ij.2+2) *
        mixedPair t p μ φ ij.1 ij.2) atTop (𝓝 0) := by
  refine ⟨patch_limit h,fun μ φ => ?_⟩
  simp only [mixedPair_zero h,mul_zero]
  exact tendsto_const_nhds

/-- Distributional identification on a compact patch. The unknowns L and P
are order-zero pairings with the complex Hessian of the test function.
The two input identities state integration by parts, once with the limit
against a smooth stage and once between smooth stages. -/
theorem family_distribution_test (h : ∀ x ∈ K, FamilyGerm t p x) :
    ∃ u : C(K,ℝ), Tendsto (patchStage h) atTop (𝓝 u) ∧
      ∀ (μ : Measure K) (φ : ℕ → ℕ → K → ℂ)
        (L : C(K,ℝ) →L[ℝ] ℂ) (P : ℕ → C(K,ℝ) →L[ℝ] ℂ),
        (∀ i, L (patchStage h i) = P i u) →
        (∀ i j, P i (patchStage h j) = mixedPair t p μ (φ i j) i j) →
        L u = 0 := by
  obtain ⟨u,hu⟩ := patch_limit h
  refine ⟨u,hu,?_⟩
  intro μ φ L P hL hP
  exact square_test μ u _ hu L P
    (fun i x => localD t p i x) (fun i x => localFS t p i x) φ
    (fun _ _ => fs_weight _) (fun x => family_local_derivative (h x x.property)) hL hP

end DMM
