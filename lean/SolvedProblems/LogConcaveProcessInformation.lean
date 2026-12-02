module

public import SolvedProblems.ProcessInformationStandardization
public import SolvedProblems.ProcessInformationFiniteProjections

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal NNReal MeasureTheory

/-- Li's conjectured process CLT fails. Blocks are ordered by their latent
coordinate followed by alternating uniform and noise coordinates. The quantified
prefixes cover every positive length. Every finite coordinate selection has a
log-concave Lebesgue density and the variance ratio tends to one quarter.
At block endpoints the standardized law converges to the specified nonnormal
convolution of a nondegenerate Gaussian and a bounded nonconstant law. -/
theorem process_counterexample :
    (∀n:ℕ,0<n→∃k j l,j≤blockSize k ∧ l≤j ∧ j≤l+1 ∧ coords k j l=n) ∧
    ∃ (P:ProbabilityMeasure Path) (ρ:∀k j l,Prefix k j l→ℝ)
      (B L:ProbabilityMeasure ℝ) (v:ℝ≥0),
      FiniteProjectionDensities P ∧
      (∀k j l (hj:j≤blockSize k) (hl:l≤j),j≤l+1 →
        (P.map (projection hj (hl.trans hj)):Measure (Prefix k j l))=densityMeasure (ρ k j l) ∧
        Measurable (ρ k j l) ∧ (∀p,0≤ρ k j l p) ∧ LogDensity (ρ k j l) ∧
        MemLp (information (ρ k j l)) 2 (densityMeasure (ρ k j l))) ∧
      (∀ε:ℝ,0<ε→∃N:ℕ,∀k j l,j≤blockSize k→l≤j→j≤l+1→N≤coords k j l→
        |variance (information (ρ k j l)) (densityMeasure (ρ k j l))/(coords k j l:ℝ)-1/4|<ε) ∧
      0<v ∧ (∃C:ℝ,∀ᵐ x ∂(B:Measure ℝ),|x|≤C) ∧
      0<variance id (B:Measure ℝ) ∧
      (L:Measure ℝ)=(B:Measure ℝ) ∗ gaussianReal 0 v ∧
      variance id (L:Measure ℝ)=1 ∧ (∀a:ℝ,∀w:ℝ≥0,(L:Measure ℝ)≠gaussianReal a w) ∧
      Tendsto (fun k=>
        (P.map (projection (k:=k) (j:=blockSize k) (l:=blockSize k) le_rfl le_rfl)).map
          (standardized (ρ k (blockSize k) (blockSize k)))) atTop (𝓝 L) := by
  refine ⟨fun _=>all_lengths,process,prefixPdf,⟨boundedLaw,inferInstance⟩,limitLaw,gaussianVariance,
    all_finite_marginals,?_,?_,gaussianVariance_pos,boundedLaw_compact,?_,rfl,limit_moments.2,limit_not_gaussian,?_⟩
  · intro k j l hj hl _
    have prob:=(projection_law hj (hl.trans hj)).map_eq.trans (prefix_density ..)
    refine ⟨prob,prefix_meas ..,prefix_nn _ _ _,prefix_shape hj,?_⟩
    rw [←prefix_density]
    apply (memLp_congr_ae (prefix_info (k:=k) (j:=j) (l:=l))).mpr
    exact (prefix_lp hj).add (memLp_const ((k+1)*log (massOf latentWeight)))
  · intro ε he;obtain ⟨n,hn⟩:=variance_quarter ε he
    refine ⟨n,fun k j l hj hl close len=>?_⟩
    rw [←prefix_density];exact hn k j l hj hl close len
  · change 0<variance id boundedLaw;rw [boundedLaw_variance];positivity [latentVariance_pos]
  · apply process_endpoint_clt.congr'
    filter_upwards with k;apply Subtype.ext
    change (prefixLaw k (blockSize k) (blockSize k)).map _=((process:Measure Path).map _).map _
    rw [(projection_law (k:=k) (j:=blockSize k) (l:=blockSize k) le_rfl le_rfl).map_eq]

end ProcessInformation
