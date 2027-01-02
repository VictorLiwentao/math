import DMM.Potential
import DMM.Conic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-! Mixed forms and passage to continuous potentials. The test functionals
are provided externally. In the intended application they are obtained by
pairing dd^c u against a fixed dd^c test form times a continuous weight. -/
noncomputable section
namespace DMM
open Function Filter Topology MeasureTheory

abbrev MetricCoeffs := Ambient → Ambient → ℂ
abbrev TangentMap := Patch →L[ℂ] Ambient

def mixed (h g : MetricCoeffs) (D E : TangentMap) : ℂ :=
  h (D firstVec) (D firstVec) * g (E secondVec) (E secondVec) +
  h (D secondVec) (D secondVec) * g (E firstVec) (E firstVec) -
  h (D firstVec) (D secondVec) * g (E secondVec) (E firstVec) -
  h (D secondVec) (D firstVec) * g (E firstVec) (E secondVec)

/-- The input covector must be common to both stages. Individual rank
bounds on D and E would be insufficient. -/
theorem mixed_zero {h g : MetricCoeffs} (hh : weightLaw h) (hg : weightLaw g)
    (α : Patch →L[ℂ] ℂ) (β γ : ℂ →L[ℂ] Ambient) :
    mixed h g (β.comp α) (γ.comp α) = 0 := by
  have e (b : ℂ →L[ℂ] Ambient) (x : Patch) : b.comp α x = α x • b 1 := by
    change b (α x) = _
    rw [← map_smul,smul_eq_mul,mul_one]
  unfold mixed
  unfold weightLaw at hh hg
  simp only [e,hh,hg]
  ring

theorem family_derivative
    (out : Point ℂ → Ambient) (hom : ∀ c : ℂ, c ≠ 0 → ∀ p, out (scaled c p) = out p)
    (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x : Patch) (j : Side)
    (live : ∀ᶠ y in 𝓝 x, onCurve (t y) (p y) ∧ pivot j (F (t y) (p y)) ≠ 0)
    (smooth₁ : DifferentiableAt ℂ (fun y => coord j (F (t y) (p y))) x)
    (smooth₂ : DifferentiableAt ℂ (fun z => out ((F 0)^[n] (param j z)))
       (coord j (F (t x) (p x)))) :
    ∃ β : ℂ →L[ℂ] Ambient, fderiv ℂ (fun y => out ((F (t y))^[n+1] (p y))) x =
       β.comp (fderiv ℂ (fun y => coord j (F (t y) (p y))) x) := by
  refine ⟨_, HasFDerivAt.fderiv ((smooth₂.hasFDerivAt.comp x
    smooth₁.hasFDerivAt).congr_of_eventuallyEq ?_)⟩
  filter_upwards [live] with y hy
  exact chart_formula out hom n (t y) (p y) hy.1 j hy.2

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def stage {D : Set ℂ} (hf : ∀ t ∈ D, BaseFree t) (z : C(K, ℂ × V4))
    (hz : ∀ x, z x ∈ liveCone D) (n : ℕ) : C(K, ℝ) :=
  ⟨potential (n+1) ∘ z, (potential_continuous hf _).comp_continuous z.continuous hz⟩

theorem stage_limit {D : Set ℂ} (hc : IsCompact D) (hf : ∀ t ∈ D, BaseFree t)
    (z : C(K, ℂ × V4)) (hz : ∀ x, z x ∈ liveCone D) :
    ∃ v : C(K, ℝ), Tendsto (stage hf z hz) atTop (𝓝 v) := by
  obtain ⟨u,hu,hl⟩ := uniform_potential hc hf
  refine ⟨⟨u ∘ z,hu.comp_continuous z.continuous hz⟩,?_⟩
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε he
  have h := (Metric.tendstoUniformlyOn_iff.mp hl) ε he
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n hn x
  exact hn _ (hz x)

omit [CompactSpace K] in
/-- For a fixed compactly supported smooth test φ, L is the order-zero
functional w ↦ ⟨dd^c u, w dd^c φ⟩ and P i is the corresponding smooth-stage
functional. The first identity is distributional integration by parts with
a smooth stage. The second is smooth Stokes and the pullback formula.
There is no assumption of weak convergence of the squares. -/
theorem square_test [MeasurableSpace K]
    (μ : Measure K) (u : C(K,ℝ)) (v : ℕ → C(K,ℝ)) (hv : Tendsto v atTop (𝓝 u))
    (L : C(K,ℝ) →L[ℝ] ℂ) (P : ℕ → C(K,ℝ) →L[ℝ] ℂ)
    (D : ℕ → K → TangentMap) (h : ℕ → K → MetricCoeffs) (w : ℕ → ℕ → K → ℂ)
    (metric : ∀ i x, weightLaw (h i x))
    (chart : ∀ x, ∃ α : Patch →L[ℂ] ℂ, ∀ i, ∃ β : ℂ →L[ℂ] Ambient, D i x = β.comp α)
    (swap : ∀ i, L (v i) = P i u)
    (stokes : ∀ i j, P i (v j) =
      ∫ x, w i j x * mixed (h i x) (h j x) (D i x) (D j x) ∂μ) :
    L u = 0 := by
  have zero (i j : ℕ) : P i (v j) = 0 := by
    rw [stokes]
    have hz (x : K) : mixed (h i x) (h j x) (D i x) (D j x) = 0 := by
      obtain ⟨a,ha⟩ := chart x
      obtain ⟨b,hb⟩ := ha i
      obtain ⟨c,hc⟩ := ha j
      rw [hb,hc]
      exact mixed_zero (metric i x) (metric j x) _ _ _
    simp only [hz,mul_zero,integral_zero]
  have mid (i : ℕ) : L (v i) = 0 := by
    rw [swap]
    exact tendsto_nhds_unique (((P i).continuous.tendsto _).comp hv)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun j => (zero i j).symm)))
  exact tendsto_nhds_unique ((L.continuous.tendsto _).comp hv)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun i => (mid i).symm)))

end DMM
