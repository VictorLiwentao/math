module

public import SolvedProblems.SibsonPower

/-! A common signal representation for planar laws and arbitrary finite priors.
The two comparison inputs here are proved from the radial majorization theorems. -/

@[expose] public section
noncomputable section

namespace RadialMixture.Sibson
open MeasureTheory Set Filter Metric
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure X) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {U V : X → E}

def mixture (μ : Measure X) (U : X → E) (g : ℝ → ℝ) (z : E) :=
  ∫ x, g ‖z-U x‖ ∂μ

omit [Nontrivial E] in
theorem radial_meas (hg : IsRadialProfile g E) : Measurable (fun z : E => g ‖z‖) := by
  apply measurable_of_measurable_on_compl_singleton (0:E)
  let r (z : ({0}ᶜ : Set E)) : Ioi (0:ℝ) := ⟨‖(z:E)‖,norm_pos_iff.mpr z.2⟩
  have hr : Measurable r := (measurable_norm.comp measurable_subtype_coe).subtype_mk
  have a : Antitone (fun s : Ioi (0:ℝ) => g s) := fun _ _ h => hg.2.1 (by exact Subtype.property _) (by exact Subtype.property _) h
  exact a.measurable.comp hr

omit [Nontrivial E] in
theorem mixture_meas (hU : Measurable U) (hg : IsRadialProfile g E) :
    Measurable (mixture μ U g) := by
  have h : Measurable (fun p : E × X => g ‖p.1 - U p.2‖) :=
    (radial_meas hg).comp (measurable_fst.sub (hU.comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem mixture_int (hU : Measurable U) (hg : IsRadialProfile g E) :
    Integrable (mixture μ U g) := by
  have h : Measurable (fun p : X × E => g ‖p.2 - U p.1‖) :=
    (radial_meas hg).comp (measurable_snd.sub (hU.comp measurable_fst))
  have hi : Integrable (fun p : X × E => g ‖p.2 - U p.1‖) (μ.prod volume) := by
    apply (integrable_prod_iff h.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => profile_shift_int hg (U x)),?_⟩
    have hc (x : X) : (∫ z : E, ‖g ‖z - U x‖‖) = ∫ z : E, ‖g ‖z‖‖ :=
      by simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) (fun z : E => ‖g ‖z‖‖) (-U x)
    simp_rw [hc]
    exact integrable_const _
  exact hi.integral_prod_right

omit [IsProbabilityMeasure μ] [Nontrivial E] in
theorem mixture_nn (U : X → E) (hg : IsRadialProfile g E) (z : E) :
    0 ≤ mixture μ U g z := integral_nonneg fun _ => hg.1 _ (norm_nonneg _)

def Comparison (μ : Measure X) (U V : X → E) : Prop :=
  ∀ g : ℝ → ℝ, IsRadialProfile g E → Majorizes (mixture μ U g) (mixture μ V g)

theorem planar (μ : Measure ℂ) [IsProbabilityMeasure μ] {T : ℂ → ℂ}
    (hT : LipschitzWith 1 T) : Comparison μ id T := by
  intro g hg
  exact arbitrary_signal_of_ball_hinges hT.continuous
    (fun S => ball_hinges_of_motion S id T (planar_motion S id T
      fun i _ j _ => by simpa using hT.dist_le_mul i j)) μ hg

theorem finite [Fintype X] [DecidableEq X] [MeasurableSingletonClass X]
    (motion : AnalyticMotion Finset.univ (embed ∘ U) (embed ∘ V)) : Comparison μ U V := by
  intro g hg
  let h := fun i r => μ.real {i} * g r
  have hi : ∀ i ∈ Finset.univ, IsRadialProfile (h i) E := by
    intro i _
    have hn : 0 ≤ μ.real {i} := ENNReal.toReal_nonneg
    exact ⟨fun r hr => mul_nonneg hn (hg.1 _ hr),
      fun _ ha _ hb hle => mul_le_mul_of_nonneg_left (hg.2.1 ha hb hle) hn,
      hg.2.2.const_mul _⟩
  have he (W : X → E) : mixture μ W g = profileSum Finset.univ W h := by
    funext z
    simp only [mixture,integral_fintype Integrable.of_finite,smul_eq_mul,profileSum,h]
  rw [he,he]
  exact profile_contraction _ _ _ motion h hi

/-- Cap the powered profile at height n and cut it off outside radius n. -/
def trunc (g : ℝ → ℝ) (a : ℝ) (n : ℕ) (r : ℝ) :=
  if r ≤ n then min (g r ^ a) n else 0

omit [Nontrivial E] in
theorem trunc_bounds (hg : IsRadialProfile g E) (a : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ trunc g a n r ∧ trunc g a n r ≤ n := by
  unfold trunc
  split
  · exact ⟨le_min (Real.rpow_nonneg (hg.1 _ hr) _) (by positivity),min_le_right _ _⟩
  · simp

omit [Nontrivial E] in
theorem trunc_profile (hg : IsRadialProfile g E) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsRadialProfile (trunc g a n) E := by
  refine ⟨fun r hr => (trunc_bounds hg a n hr).1,?_,?_⟩
  · intro s hs t ht h
    by_cases hh : t ≤ (n:ℝ)
    · rw [trunc,trunc,ite_eq_left hh,ite_eq_left (h.trans hh)]
      exact min_le_min (Real.rpow_le_rpow (hg.1 _ (le_of_lt ht))
        (hg.2.1 hs ht h) ha.le) le_rfl
    · rw [trunc,ite_eq_right hh]
      exact (trunc_bounds hg a n (le_of_lt hs)).1
  · have hb : Integrable ((closedBall (0:E) n).indicator (fun _ => (n:ℝ))) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
    apply hb.mono'
    · apply Measurable.aestronglyMeasurable
      exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (((radial_meas hg).pow_const a).min measurable_const) measurable_const
    · apply ae_of_all
      intro z
      rw [Real.norm_eq_abs,abs_of_nonneg (trunc_bounds hg a n (norm_nonneg z)).1]
      by_cases h : ‖z‖ ≤ n
      · rw [indicator_of_mem (by simpa using h : z ∈ closedBall (0:E) n)]
        exact (trunc_bounds hg a n (norm_nonneg z)).2
      · simp [trunc,h]

end RadialMixture.Sibson
