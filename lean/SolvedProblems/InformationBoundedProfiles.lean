module

public import SolvedProblems.InformationProfileLimit
public import SolvedProblems.InformationProfileSources
public import SolvedProblems.InformationCenteredConvergence
public import SolvedProblems.InformationZeroLimit

@[expose] public section
noncomputable section
namespace InformationFluctuations
open Real Filter Set MeasureTheory Topology

def targetProfile (s : Set ℝ) (H : ℝ→ℝ) : ℝ→ℝ := s.indicator (fun z=>exp (H z-z^2/2))

theorem center_prob {p : ℝ→ℝ} (mp : Measurable p) (pn : ∀z,0≤p z) (pp : 0<massOf p) (a : ℝ) :
    IsProbabilityMeasure (centeredMeasure p a) := by
  letI := normalized_probability mp pn pp
  unfold centeredMeasure; infer_instance

theorem scaling_limit : Tendsto (fun n => rootDim n/sqrt (dim (n+1))) atTop (𝓝 1) := by
  have base : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp base
  have rat : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub inv
    rw [sub_zero] at h
    apply h.congr; intro n; field_simp [show (n:ℝ)+2≠0 by positivity];ring
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp rat
  rw [Real.sqrt_one] at h
  apply h.congr;intro n
  simp only [Function.comp_apply,rootDim,dim,Nat.cast_succ,Real.sqrt_div (by positivity : 0≤(n:ℝ)+1)]
  ring_nf

theorem bounded_profile_realizable {s : Set ℝ} (hs : MeasurableSet s) {H : ℝ→ℝ}
    (hm : Measurable H) (hc : ConcaveOn ℝ s H) {L M : ℝ} (bd : s⊆Icc (-L) L)
    (upper : ∀z∈s,H z≤M) (pos : 0<massOf (targetProfile s H)) :
    ∃ μ : ProbabilityMeasure ℝ, μ.toMeasure=centeredMeasure (targetProfile s H) 1 ∧ WeakInfoLimit μ := by
  classical
  let p := targetProfile s H
  let P (n : ℕ) := s.indicator (profileWeight n H)
  let B := (Icc (-L) L).indicator (fun _ => exp M)
  have Bint : Integrable B := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C:=exp M) measure_Icc_lt_top.ne)
  have Bwt : Integrable (fun z => |z| * B z) := by
    apply (Bint.const_mul L).mono' (by dsimp [B];fun_prop (disch:=measurability))
    apply ae_of_all;intro z;by_cases hz : z∈Icc (-L) L
    · simpa [B,hz,abs_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr hz) (exp_pos M).le
    · simp [B,hz]
  have pm : Measurable p := Measurable.indicator (by fun_prop) hs
  have pn (z) : 0≤p z := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have mw (n) : Measurable (profileWidth n H) := by unfold profileWidth;fun_prop
  have mP (n) : Measurable (P n) := by apply Measurable.indicator _ hs; unfold profileWeight;fun_prop
  have nP (n z) : 0≤P n z := by
    apply indicator_nonneg _ z; intro x _;unfold profileWeight;positivity
  have bP (n z) : P n z≤B z := by
    by_cases hz : z∈s
    · simpa [P,B,hz,bd hz] using (profile_weight_bound n H z).trans (exp_le_exp.mpr (upper z hz))
    · simp [P,B,hz];exact indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have limP z : Tendsto (fun n=>P n z) atTop (𝓝 (p z)) := by
    by_cases hz : z∈s <;> simp only [P,p,targetProfile,indicator_apply,if_pos,if_neg,hz]
    · exact profile_weight_limit H z
    · exact tendsto_const_nhds
  have masses : Tendsto (fun n=>massOf (P n)) atTop (𝓝 (massOf p)) :=
    tendsto_integral_of_dominated_convergence B (fun n=>(mP n).aestronglyMeasurable) Bint
      (fun n => ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (nP n z)] using bP n z) (ae_of_all _ limP)
  let μ : ProbabilityMeasure ℝ := ⟨centeredMeasure p 1,center_prob pm pn pos _⟩
  let scale n := rootDim n/sqrt (dim (n+1))
  have choose_src (n) (hn : 0<massOf (P n)) : ∃ src : InformationSource (n+1),
      src.law.toMeasure = centeredMeasure (P n) (scale n) := by
    have cv : ConcaveOn ℝ s (profileWidth n H) := by
      refine ⟨hc.1,?_⟩;intro x hx y hy a b ha hb hab
      have h := mul_le_mul_of_nonneg_left (hc.2 hx hy ha hb hab) (sq_nonneg (shortStep n))
      change _ ≤ 1+shortStep n*(a*x+b*y)+(shortStep n)^2*H (a*x+b*y)
      dsimp [profileWidth] at *;nlinarith only [h,hab]
    have same : profileMarginal (n+1) s (profileWidth n H) (rootDim n) (massOf (P n))=normalizedDensity (P n) := by
      funext z;by_cases hz : z∈s <;> simp [profileMarginal,normalizedDensity,P,profileWeight,hz]
    have prob := normalized_probability (mP n) (nP n) hn
    have int : Integrable id (densityMeasure (normalizedDensity (P n))) := by
      rw [density_integrable (ρ:=normalizedDensity (P n)) ((mP n).div_const _) (fun z => div_nonneg (nP n z) hn.le)]
      have b : Integrable (fun z => z*P n z) := Bwt.mono' (measurable_id.mul (mP n)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nP n z)] using mul_le_mul_of_nonneg_left (bP n z) (abs_nonneg z))
      apply (b.div_const (massOf (P n))).congr; filter_upwards with z; unfold normalizedDensity;dsimp;ring
    obtain ⟨src,Hsrc⟩ := profile_source hs (mw n) cv (rootDim n) hn (same.symm ▸ prob) (same.symm ▸ int)
    refine ⟨src,?_⟩
    rw [same,normalized_mean (mP n) (nP n) hn] at Hsrc
    rw [Hsrc,centeredMeasure]
    congr 1;funext z;dsimp [scale];ring
  let src n := if hn : 0<massOf (P n) then (choose_src n hn).choose else unitLawSource (n+1)
  have ls : ∀ᶠ n in atTop,(src n).law.toMeasure = centeredMeasure (P n) (scale n) := by
    filter_upwards [masses.eventually_const_lt pos] with n hn
    simpa only [src,dif_pos hn] using (choose_src n hn).choose_spec
  refine ⟨μ,rfl,(fun n=>n+1),src,tendsto_add_atTop_nat 1,?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  apply (centered_convergence mP nP bP Bint Bwt limP pm pos scaling_limit φ).congr'
  filter_upwards [ls] with n hn;rw [←hn]

end InformationFluctuations
