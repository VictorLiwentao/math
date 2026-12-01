module

public import SolvedProblems.GaussianWidthConcentration
public import SolvedProblems.GaussianRandomSections
public import SolvedProblems.EuclideanFiniteNet
public import SolvedProblems.BanachEllipsoidMagnitude

@[expose] public section
noncomputable section
namespace BanachMagnitude.Dvoretzky
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

/-- The Gaussian mean can exceed any prescribed multiple of the operator norm. -/
def LargeWidth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ R : ℝ, 0<R → ∃ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] X), R*‖A‖<width A

theorem contractive_section (hw : LargeWidth X) {δ : ℝ} (hδ : 0<δ) (hs : δ<1/4) :
    ∃ S : EuclideanSpace ℝ ι →L[ℝ] X, (∀x,‖S x‖≤‖x‖) ∧ ∀x,(1-6*δ)*‖x‖≤‖S x‖ := by
  classical
  obtain ⟨T,unit,cover⟩ := finite_sphere_net (V:=EuclideanSpace ℝ ι) δ hδ
  obtain ⟨n,A,large⟩ := hw (((T.card:ℝ)+1)*π/δ) (by positivity)
  let E := EuclideanSpace ℝ (Fin n)
  let μ := Measure.pi fun _ : ι => stdGaussian E
  let F := fun (u : EuclideanSpace ℝ ι) (g : ι→E) => |‖gaussianLinear A g u‖-width A|
  have i : Integrable (fun x => |‖A x‖-width A|) (stdGaussian E) :=
    ((norm_integrable A).sub (integrable_const _)).abs
  have int (u) (hu : u∈T) : Integrable (F u) μ := by
    simp only [F,gaussianLinear_apply]
    exact (gaussianSum_law u (unit u hu)).integrable_comp_of_integrable i
  have mean (u) (hu : u∈T) : (∫g,F u g ∂μ) ≤ π*‖A‖ := by
    dsimp [F]; simp only [gaussianLinear_apply]
    have H := gaussianSum_law (E:=E) u (unit u hu)
    have im := i.aestronglyMeasurable
    rw [←H.map_eq] at im
    rw [←integral_map H.measurable.aemeasurable im,H.map_eq]
    exact gaussian_width_deviation A
  have positive : 0<width A := (mul_nonneg (by positivity) (norm_nonneg A)).trans_lt large
  have total : (∫g,∑ u∈T,F u g ∂μ)<δ*width A := by
    rw [integral_finsetSum _ int]
    calc
      _ ≤ ∑ _u∈T,π*‖A‖ := Finset.sum_le_sum mean
      _ = (T.card:ℝ)*(π*‖A‖) := by simp
      _ < _ := by
        rw [div_mul_eq_mul_div,div_lt_iff₀ hδ] at large
        nlinarith [mul_nonneg pi_pos.le (norm_nonneg A)]
  obtain ⟨g,hg⟩ : ∃g : ι→E, (∑ u∈T,F u g)<δ*width A := by
    by_contra! hn
    have H := integral_mono (μ:=μ) (integrable_const (δ*width A))
      (integrable_finsetSum T int) hn
    have hconst : (∫ _ : ι→E, δ*width A ∂μ) = δ*width A := by simp [μ]
    rw [hconst] at H
    exact H.not_gt total
  let B := (width A)⁻¹ • gaussianLinear A g
  apply extend_sphere_net hδ hs T cover B
  intro u hu
  have one := (Finset.single_le_sum (f:=fun v => F v g) (fun v _ => abs_nonneg _) hu).trans hg.le
  have eq : ‖B u‖-1 = (‖gaussianLinear A g u‖-width A)/width A := by
    simp [B,norm_smul,Real.norm_eq_abs,abs_of_pos positive]
    field_simp
  rw [eq,abs_div,abs_of_pos positive,div_le_iff₀ positive]
  exact one

theorem euclideanSections_of_largeWidth (h : LargeWidth X) : BanachMagnitude.EuclideanSections X := by
  intro d m
  let δ (k : ℕ) : ℝ := 1/((k:ℝ)+10)
  have pos (k) : 0<δ k := by dsimp [δ];positivity
  have small (k) : δ k<1/4 := by
    dsimp [δ];apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr;push_cast;linarith
  choose S upper lower using fun k => contractive_section (ι:=Fin d × Fin m) h (pos k) (small k)
  refine ⟨fun k => (S k).toLinearMap,upper,fun x y => ?_⟩
  have z : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ((tendsto_add_atTop_iff_nat 10).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)))
  have hc : Tendsto (fun k => (1-6*δ k)*‖x-y‖) atTop (𝓝 ‖x-y‖) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (z.const_mul 6)).mul_const ‖x-y‖
  simp only [dist_eq_norm,ContinuousLinearMap.coe_coe,←map_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc tendsto_const_nhds
    (fun k => lower k _) (fun k => upper k _)

end BanachMagnitude.Dvoretzky
