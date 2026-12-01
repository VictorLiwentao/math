module

public import SolvedProblems.InformationLimitLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

def massOf (p : ℝ→ℝ) := ∫ z,p z
def meanOf (p : ℝ→ℝ) := (∫ z,z*p z)/massOf p
def normalizedDensity (p : ℝ→ℝ) (z : ℝ) := p z / massOf p
def centeredMeasure (p : ℝ→ℝ) (a : ℝ) :=
  (densityMeasure (normalizedDensity p)).map (fun z => a*(z-meanOf p))

theorem normalized_probability {p : ℝ→ℝ} (hp : Measurable p) (nn : ∀z,0≤p z)
    (pos : 0<massOf p) : IsProbabilityMeasure (densityMeasure (normalizedDensity p)) := by
  have f := hp.div_const (massOf p)
  have eq := density_integral (ρ:=normalizedDensity p) f (fun z => div_nonneg (nn z) pos.le) (fun _ => 1)
  simp only [normalizedDensity,mul_one,integral_div,integral_const,smul_eq_mul] at eq
  apply isProbabilityMeasure_iff_real.mpr
  simpa [massOf,div_self (show (∫z,p z)≠0 from pos.ne')] using eq

theorem normalized_mean {p : ℝ→ℝ} (hp : Measurable p) (nn : ∀z,0≤p z) (pos : 0<massOf p) :
    ∫ z,z ∂densityMeasure (normalizedDensity p) = meanOf p := by
  rw [density_integral (ρ:=normalizedDensity p) (hp.div_const _) (fun z => div_nonneg (nn z) pos.le)]
  unfold meanOf normalizedDensity; rw [←integral_div]
  apply integral_congr_ae;filter_upwards with z;ring

theorem centered_test (φ : BoundedContinuousFunction ℝ ℝ) {p : ℝ→ℝ} (hp : Measurable p)
    (nn : ∀z,0≤p z) (pos : 0<massOf p) (a : ℝ) :
    ∫ z, φ z ∂centeredMeasure p a = (∫ z,p z*φ (a*(z-meanOf p)))/massOf p := by
  rw [centeredMeasure,integral_map (by fun_prop) φ.continuous.aestronglyMeasurable,
    density_integral (ρ:=normalizedDensity p) (hp.div_const _) (fun z => div_nonneg (nn z) pos.le),←integral_div]
  apply integral_congr_ae;filter_upwards with z;unfold normalizedDensity;ring

/-- Dominated convergence simultaneously controls the means, normalization and
weak convergence of the centered measures. Only the final indices need positive mass. -/
theorem centered_convergence {P : ℕ → ℝ→ℝ} {p B : ℝ→ℝ} {a : ℕ→ℝ}
    (meas : ∀ n,Measurable (P n)) (nn : ∀ n z,0≤P n z) (bnd : ∀ n z,P n z ≤ B z)
    (integr : Integrable B) (weighted : Integrable (fun z => |z| * B z))
    (limit : ∀z,Tendsto (fun n=>P n z) atTop (𝓝 (p z))) (mp : Measurable p)
    (pp : 0<massOf p) (ha : Tendsto a atTop (𝓝 1)) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ z,φ z ∂centeredMeasure (P n) (a n)) atTop (𝓝 (∫ z,φ z ∂centeredMeasure p 1)) := by
  have nnp z : 0≤p z := ge_of_tendsto' (limit z) (fun n => nn n z)
  have zm : Tendsto (fun n=>massOf (P n)) atTop (𝓝 (massOf p)) :=
    tendsto_integral_of_dominated_convergence B (fun n=>(meas n).aestronglyMeasurable) integr
      (fun n => ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (nn n z)] using bnd n z)) (ae_of_all _ limit)
  have mom := tendsto_integral_of_dominated_convergence (F:=fun n z => z*P n z) (fun z => |z| * B z)
    (fun n => (measurable_id.mul (meas n)).aestronglyMeasurable) weighted
    (fun n => ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_mul, abs_of_nonneg (nn n z)] using (mul_le_mul_of_nonneg_left (bnd n z) (abs_nonneg z))))
    (ae_of_all _ fun z => (limit z).const_mul z)
  have means : Tendsto (fun n=>meanOf (P n)) atTop (𝓝 (meanOf p)) := mom.div zm pp.ne'
  have labs (n) : Measurable (fun z => P n z*φ (a n*(z-meanOf (P n)))) :=
    (meas n).mul (φ.continuous.measurable.comp (measurable_const.mul (measurable_id.sub_const _)))
  have numer := tendsto_integral_of_dominated_convergence (F:=fun n z=>P n z*φ (a n*(z-meanOf (P n))))
    (fun z=>B z*‖φ‖) (fun n=>(labs n).aestronglyMeasurable) (integr.mul_const _)
    (fun n => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn n z)]
      exact mul_le_mul (bnd n z) (φ.norm_coe_le_norm _) (abs_nonneg _) ((nn n z).trans (bnd n z)))
    (ae_of_all _ fun z => (limit z).mul (φ.continuous.continuousAt.tendsto.comp (ha.mul (tendsto_const_nhds.sub means))))
  rw [centered_test φ mp nnp pp]
  apply (numer.div zm pp.ne').congr'
  filter_upwards [zm.eventually_const_lt pp] with n hn
  exact (centered_test φ (meas n) (nn n) hn _).symm

theorem weak_limit_diagonal {u : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : ∀ᶠ n in atTop, WeakInfoLimit (u n)) (hu : Tendsto u atTop (𝓝 μ)) : WeakInfoLimit μ := by
  classical
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure ℝ)
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have pick (n : ℕ) : ∃ (d : ℕ) (s : InformationSource d), n ≤ d ∧ dist s.law (u (n+k)) < 1/((n:ℝ)+1) := by
    obtain ⟨d,s,hd,hs⟩ := hk (n+k) (Nat.le_add_left ..)
    obtain ⟨m,hm,hs'⟩ := ((hd.eventually_ge_atTop n).and (Metric.tendsto_nhds.mp hs _ (by positivity : 0<1/((n:ℝ)+1)))).exists
    exact ⟨d m,s m,hm,hs'⟩
  choose d s hd hs using pick
  refine ⟨d,s,tendsto_atTop_mono hd tendsto_id,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg) (fun n => (dist_triangle _ (u (n+k)) _).trans (add_le_add_left (hs n).le _)) _
  simpa only [zero_add,Function.comp_apply] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).add
    (tendsto_iff_dist_tendsto_zero.mp (hu.comp (tendsto_add_atTop_nat k)))

end InformationFluctuations
