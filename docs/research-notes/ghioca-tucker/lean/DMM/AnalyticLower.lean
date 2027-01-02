import DMM.AnalyticLimit
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.Clopen

/-! An independent lower test. A continuous homogeneous escape rate cannot
be harmonic on every holomorphic lift of a compact connected projective
curve. This bypasses any assumption about measures of first powers. -/
noncomputable section
namespace DMM
open Function Topology Filter Set InnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]

/-- A continuous function locally of the form |holomorphic| in nonconstant
charts must be constant on a compact connected curve. The filter equality
is satisfied by any local parametrization onto a neighborhood. -/
theorem local_modulus_constant (v : X → ℝ) (loc : ∀ x, ∃ (γ : ℂ → X) (f : ℂ → ℂ),
    γ 0 = x ∧ map γ (𝓝 0) = 𝓝 x ∧
    (∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ f z) ∧
    (∀ᶠ z in 𝓝 (0:ℂ), ‖f z‖ = v (γ z))) (a b : X) :
    v a = v b := by
  have hc : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨γ,f,h₀,hγ,hf,hh⟩ := loc x
    have eq : ContinuousAt (v ∘ γ) 0 := hf.self_of_nhds.continuousAt.norm.congr hh
    change Tendsto v (𝓝 x) (𝓝 (v x))
    rw [← hγ,tendsto_map'_iff,← h₀]
    exact eq
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨a,mem_univ _⟩ hc.continuousOn
  let S := {x | v x = v m}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change v x = v m at hx
    obtain ⟨γ,f,h₀,hγ,hf,hh⟩ := loc x
    have top : ‖f 0‖ = v m := hh.self_of_nhds.trans (h₀ ▸ hx)
    have ma : IsLocalMax (norm ∘ f) 0 := by
      filter_upwards [hh] with z hz
      change ‖f z‖ ≤ ‖f 0‖
      rw [top,hz]
      exact hm (mem_univ _)
    change ∀ᶠ y in 𝓝 x, v y = v m
    rw [← hγ,eventually_map]
    filter_upwards [hh, Complex.norm_eventually_eq_of_isLocalMax hf ma] with z hz h
    exact hz.symm.trans (h.trans top)
  have cl : IsClopen S := ⟨isClosed_eq hc continuous_const,ho⟩
  have hall : S = univ := cl.eq_univ ⟨m,rfl⟩
  have e (x : X) : v x = v m := show x ∈ S from hall.symm ▸ mem_univ x
  exact (e a).trans (e b).symm

/-- A local harmonic function has a local holomorphic real-part lift. -/
lemma harmonic_germ {f : ℂ → ℝ} (h : HarmonicAt f 0) :
    ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ F z ∧ (F z).re = f z := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp h.eventually
  obtain ⟨F,hF,heq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := f) (z := 0) (R := ε) (fun _ hz => hs hz)
  refine ⟨F,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) he] with z hz
  exact ⟨(hF z hz).differentiableAt, heq hz⟩

/-- Local holomorphic lift, given arbitrary representative vectors at the
points of a projective curve. A global continuous lift is not required. -/
structure CurveLift (p : X → V4) (x : X) where
  chart : ℂ → X
  center : chart 0 = x
  covers : map chart (𝓝 0) = 𝓝 x
  lift : ℂ → V4
  hol : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ lift z
  rep : ∀ᶠ z in 𝓝 (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ lift z = c • p (chart z)

omit [CompactSpace X] [PreconnectedSpace X] in
lemma lift_height_norm (u : V4 → ℝ)
    (sc : ∀ v, v ≠ 0 → ∀ c : ℂ, c ≠ 0 → u (c • v) = Real.log ‖c‖ + u v)
    (p : X → V4) (hp : ∀ x, p x ≠ 0) (ℓ : V4 →L[ℂ] ℂ) (x : X)
    (a : CurveLift p x) (h : HarmonicAt (u ∘ a.lift) 0) :
    ∃ f : ℂ → ℂ, (∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ f z) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), ‖f z‖ = ‖ℓ (p (a.chart z))‖ * Real.exp (-u (p (a.chart z))) := by
  obtain ⟨F,hF⟩ := harmonic_germ h
  refine ⟨fun z => ℓ (a.lift z) * Complex.exp (-F z),?_,?_⟩
  · filter_upwards [a.hol,hF] with z hz hf
    exact (ℓ.differentiableAt.comp z hz).mul
      ((Complex.differentiable_exp _).comp z hf.1.neg)
  filter_upwards [a.rep,hF] with z hz hf
  obtain ⟨c,hc,e⟩ := hz
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,hf.2,comp_apply,e,sc _ (hp _) _ hc,
    map_smul,norm_smul,neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr hc)]
  field_simp [norm_ne_zero_iff.mpr hc]

/-- A linear form vanishing at one projective point and nonzero at another. -/
lemma separate_rays (v w : V4) (hv : v ≠ 0) (hw : ∀ c : ℂ, w ≠ c • v) :
    ∃ ℓ : V4 →L[ℂ] ℂ, ℓ v = 0 ∧ ℓ w ≠ 0 := by
  have hn : v.ofLp ≠ 0 := fun e => hv ((WithLp.ofLp_eq_zero 2).mp e)
  let i := pickIndex v.ofLp
  have hi : v.ofLp i ≠ 0 := pickIndex_ne hn
  let e (j : Fin 4) := PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 4 => ℂ) j
  have det : ∃ j, v.ofLp i * w.ofLp j - v.ofLp j * w.ofLp i ≠ 0 := by
    by_contra! bad
    apply hw (w.ofLp i / v.ofLp i)
    apply WithLp.ofLp_injective 2
    funext j
    rw [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
    apply (eq_div_iff hi).mpr
    simpa only [mul_comm (v.ofLp i),mul_comm (v.ofLp j)] using sub_eq_zero.mp (bad j)
  obtain ⟨j,hj⟩ := det
  refine ⟨v.ofLp i • e j - v.ofLp j • e i,?_,hj⟩
  change v.ofLp i * v.ofLp j - v.ofLp j * v.ofLp i = 0
  ring

/-- Log homogeneity rules out a globally harmonic restriction. The
nonconstancy condition only asks for two distinct rays. -/
theorem homogeneous_not_harmonic (u : V4 → ℝ)
    (sc : ∀ v, v ≠ 0 → ∀ c : ℂ, c ≠ 0 → u (c • v) = Real.log ‖c‖ + u v)
    (p : X → V4) (hp : ∀ x, p x ≠ 0) (a : ∀ x, CurveLift p x)
    {x y : X} (hne : ∀ c : ℂ, p y ≠ c • p x) :
    ∃ z : X, ¬ HarmonicAt (u ∘ (a z).lift) 0 := by
  by_contra! harm
  obtain ⟨ℓ,hx,hy⟩ := separate_rays _ _ (hp x) hne
  let H (z : X) := ‖ℓ (p z)‖ * Real.exp (-u (p z))
  have e : H x = H y := by
    apply local_modulus_constant
    intro z
    obtain ⟨f,hf,he⟩ := lift_height_norm u sc p hp ℓ z (a z) (harm z)
    exact ⟨(a z).chart, f, (a z).center, (a z).covers, hf, he⟩
  have zero : H x = 0 := by simp [H,hx]
  exact (mul_pos (norm_pos_iff.mpr hy) (Real.exp_pos (-u (p y)))).ne' (e.symm.trans zero)

/-- Every base-free quintic in the family has a continuous Green potential
on the punctured cone whose restriction to any compact connected curve
with two distinct projective points is not everywhere harmonic. -/
theorem quintic_green_nonharmonic {t : ℂ} (ht : BaseFree t)
    (p : X → V4) (hp : ∀ x, p x ≠ 0) (a : ∀ x, CurveLift p x)
    {x y : X} (hne : ∀ c : ℂ, p y ≠ c • p x) :
    ∃ u : V4 → ℝ, ContinuousOn u {v | v ≠ 0} ∧
      TendstoUniformlyOn (fun n v => potential n (t,v)) u atTop {v | v ≠ 0} ∧
      ∃ z : X, ¬ HarmonicAt (u ∘ (a z).lift) 0 := by
  obtain ⟨U,hU,hL,hsc⟩ := escape_rate (D := {t}) isCompact_singleton
    (by rintro _ rfl; exact ht)
  let inc : V4 → ℂ × V4 := fun v => (t,v)
  have sub : {v | v ≠ 0} ⊆ inc ⁻¹' liveCone {t} := fun _ h => ⟨rfl,h⟩
  refine ⟨U ∘ inc, hU.comp (continuous_const.prodMk continuous_id).continuousOn sub, ?_, ?_⟩
  · exact (hL.comp inc).mono sub
  exact homogeneous_not_harmonic _ (fun v hv => (hsc t rfl v hv).2) p hp a hne

end DMM
