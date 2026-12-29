module
public import SolvedProblems.FiniteMomentProfiles

@[expose] public section
noncomputable section
namespace FiniteMomentLaw
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

namespace Profiles
variable {k : ℕ} {e : ℝ} (P : Profiles k e)

lemma weighted_delta (z : Parameter) (a : Plane → ℝ) (μ : Measure Plane)
    (hi : Integrable (fun x => a x * baseline k x) μ)
    (hig : ∀ n, Integrable (fun x => a x * P.g n x) μ) :
    ∫ x, a x * P.delta z x ∂μ = ∑' n, (z n : ℝ) * ∫ x, a x * P.g n x ∂μ := by
  have h := hasSum_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x => (z n:ℝ) * (a x * P.g n x)) (f:=fun x => a x * P.delta z x)
    (fun n x => allowance e n * ‖a x * baseline k x‖)
    (fun n => ((hig n).const_mul _).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => by
      rw [mul_left_comm, norm_mul, norm_mul (a x), Real.norm_of_nonneg (positive_baseline k x).le,
        mul_left_comm (allowance e n)]
      exact mul_le_mul_of_nonneg_left (P.term_bound z x n) (norm_nonneg _))
    (ae_of_all _ fun x => (allowance_sum e).summable.mul_right _)
    (by
      simp_rw [tsum_mul_right, (allowance_sum e).tsum_eq]
      exact hi.norm.const_mul _)
    (ae_of_all _ fun x => by
      simpa only [delta, mul_left_comm (a x)] using ((P.summable_terms z x).hasSum.mul_left (a x)))
  simpa only [integral_const_mul] using h.tsum_eq.symm

lemma delta_setIntegral (z : Parameter) (S : Set Plane) :
    (∫ x in S, P.delta z x) = ∑' n, (z n : ℝ) * ∫ x in S, P.g n x := by
  simpa only [one_mul] using P.weighted_delta z (fun _ => 1) (volume.restrict S)
    (by simpa [IntegrableOn] using (baseline_integrable k).integrableOn (s:=S))
    (fun n => by simpa [IntegrableOn] using (P.silent n).integrable.integrableOn (s:=S))

lemma density_integral (z : Parameter) : ∫ x, P.density z x = 1 := by
  have h := P.delta_setIntegral z univ
  simp only [Measure.restrict_univ, (P.silent _).zero,mul_zero,tsum_zero] at h
  unfold density
  rw [integral_add (baseline_integrable k) (P.delta_integrable z),baseline_integrates,h,add_zero]

lemma probability (he : e ≤ 1/2) (z : Parameter) : IsProbabilityMeasure (densityLaw (P.density z)) :=
  density_probability (P.density_integrable z) (fun x => (P.density_pos he z x).le) (P.density_integral z)

lemma moments (z : Parameter) (i j : ℕ) (h : i+j ≤ k) :
    Integrable (fun x => monomial i j x * P.density z x) ∧
    ∫ x, monomial i j x * P.density z x = ∫ x, monomial i j x * baseline k x := by
  have hb : Integrable (fun x => monomial i j x * baseline k x) :=
    baseline_moment k i j (by omega) (by omega)
  have hc : Continuous (monomial i j) := by unfold monomial; fun_prop
  have hd : Integrable (fun x => monomial i j x * P.delta z x) := by
    refine Integrable.mono' (hb.norm.const_mul e)
      (hc.mul (P.smooth z).continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖monomial i j x * P.delta z x‖ ≤ e * ‖monomial i j x * baseline k x‖
    rw [norm_mul, norm_mul (monomial i j x), Real.norm_of_nonneg (positive_baseline k x).le,
      mul_left_comm, Real.norm_eq_abs (P.delta z x)]
    exact mul_le_mul_of_nonneg_left (P.delta_bound z x) (norm_nonneg _)
  simp_rw [density,mul_add]
  refine ⟨hb.add hd,?_⟩
  rw [integral_add hb hd, P.weighted_delta z _ _ hb (fun n => ((P.silent n).moments i j h).1)]
  simp only [((P.silent _).moments i j h).2,mul_zero,tsum_zero,add_zero]

lemma mass (he : e ≤ 1/2) (z : Parameter) {S : Set Plane} (hS : MeasurableSet S) :
    (densityLaw (P.density z)).real S = (densityLaw (baseline k)).real S + ∫ x in S, P.delta z x := by
  rw [mass_density (P.density_integrable z) (fun x => (P.density_pos he z x).le) hS,
    mass_density (baseline_integrable k) (fun x => (positive_baseline k x).le) hS]
  exact integral_add (baseline_integrable k).integrableOn (P.delta_integrable z).integrableOn

lemma delta_small (z : Parameter) (S : Set Plane) : |∫ x in S, P.delta z x| ≤ e := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_le_integral (P.delta_integrable z).norm
    (ae_of_all _ fun x => norm_nonneg _)).trans ?_
  refine (integral_mono (P.delta_integrable z).norm ((baseline_integrable k).const_mul e)
    (fun x => by simpa only [Real.norm_eq_abs] using P.delta_bound z x)).trans ?_
  rw [integral_const_mul,baseline_integrates,mul_one]

lemma depth_eq (he : e ≤ 1/48) (z : Parameter) :
    ∀ x, depth (densityLaw (baseline k)) x = depth (densityLaw (P.density z)) x := by
  refine unchanged_near_minimum _ _ (by norm_num : (0:ℝ)<1/48) (baseline_depth k) ?_
  intro u _ p
  have hm : MeasurableSet (half u p) := measurableSet_le (by unfold linear; fun_prop) measurable_const
  rw [P.mass (by linarith) z hm]
  by_cases h : (∫ x in half u p, P.delta z x) = 0
  · left; rw [h,add_zero]
  have h0 : 5/12 + 2*(1/48) ≤ (densityLaw (baseline k)).real (half u p) := by
    by_contra hc
    apply h
    rw [P.delta_setIntegral]
    have hh (n : ℕ) : (∫ x in half u p, P.g n x) = 0 := by
      by_contra hz
      exact hc ((P.silent n).inactive u p hz)
    simp only [hh,mul_zero,tsum_zero]
  right
  constructor <;> linarith [(abs_le.mp (P.delta_small z (half u p))).1]

lemma readout (he : e ≤ 1/2) (z : Parameter) (j : ℕ) :
    (densityLaw (P.density z)).real (lowerCut (P.slope j,0)) =
      (densityLaw (baseline k)).real (lowerCut (P.slope j,0)) + P.gain j * (z j : ℝ) := by
  rw [P.mass he z (lower_meas _), P.delta_setIntegral,tsum_eq_single j,P.cut,ite_eq_left rfl,mul_comm]
  intro n hn
  rw [P.cut, ite_eq_right hn, mul_zero]

lemma law_injective (he : e ≤ 1/2) : Function.Injective (fun z => densityLaw (P.density z)) := by
  intro z w hw
  funext n
  apply Subtype.ext
  have h := congrArg (fun μ : Measure Plane => μ.real (lowerCut (P.slope n,0))) hw
  change (densityLaw _).real _ = (densityLaw _).real _ at h
  rw [P.readout he, P.readout he] at h
  exact mul_left_cancel₀ (P.pos n).ne' (add_left_cancel h)

lemma affine (z w v : Parameter) (r : ℝ)
    (h : ∀ n, (v n:ℝ) = r * (z n:ℝ) + (1-r) * (w n:ℝ)) (x : Plane) :
    P.density v x = r * P.density z x + (1-r) * P.density w x := by
  unfold density delta
  simp_rw [h,add_mul,mul_assoc]
  rw [((P.summable_terms z x).mul_left r).tsum_add ((P.summable_terms w x).mul_left (1-r)),
    tsum_mul_left, tsum_mul_left]
  ring

lemma continuous_eval (x : Plane) : Continuous fun z => P.density z x := by
  refine continuous_const.add (continuous_tsum (f:=fun n (z : Parameter) => (z n:ℝ) * P.g n x)
    (fun n => by fun_prop) ((allowance_sum e).summable.mul_right (baseline k x)) ?_)
  exact fun n z => P.term_bound z x n

lemma at_origin : P.density origin = baseline k := by
  funext x; simp [density,delta,origin]

end Profiles

def inL1 (F : Parameter → Plane → ℝ) (h : ∀ z, Integrable (F z)) (z : Parameter) :=
  (h z).toL1 (F z)

lemma embedding_of_dominated (F : Parameter → Plane → ℝ) (h : ∀ z, Integrable (F z))
    (hs : ∀ z, Continuous (F z)) (hc : ∀ x, Continuous fun z => F z x)
    (hinj : Function.Injective F) {b : Plane → ℝ} (hb : Integrable b)
    (dom : ∀ z x, ‖F z x‖ ≤ b x) : Topology.IsEmbedding (inL1 F h) := by
  have inj : Function.Injective (inL1 F h) := by
    intro z w he
    apply hinj
    exact Measure.eq_of_ae_eq ((Integrable.toL1_eq_toL1_iff _ _ (h z) (h w)).mp he) (hs z) (hs w)
  have cont : Continuous (inL1 F h) := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have eq (w) : dist (inL1 F h w) (inL1 F h z) = ∫ x, dist (F w x) (F z x) := by
      rw [L1.dist_eq_integral_dist]
      apply integral_congr_ae
      unfold inL1
      filter_upwards [(h w).coeFn_toL1, (h z).coeFn_toL1] with x hw hz
      rw [hw,hz]
    simp_rw [eq]
    have lim := tendsto_integral_filter_of_dominated_convergence (l:=𝓝 z) (μ:=volume)
      (F:=fun w x => dist (F w x) (F z x)) (f:=fun _ => (0 : ℝ)) (fun x => b x + b x)
      (Eventually.of_forall fun w => ((hs w).dist (hs z)).aestronglyMeasurable)
      (Eventually.of_forall fun w => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg dist_nonneg]
        exact (dist_le_norm_add_norm _ _).trans (add_le_add (dom w x) (dom z x)))
      (hb.add hb)
      (ae_of_all _ fun x => tendsto_iff_dist_tendsto_zero.mp (hc x).continuousAt)
    simpa using lim
  exact (cont.isClosedEmbedding inj).isEmbedding

/-- The planar Hilbert cube, including the embedding in the norm topology of L¹.
Coordinates start at zero. The equations for affine combinations are pointwise. -/
structure CubeLaw (k : ℕ) (ε : ℝ) (H : Set Plane) where
  F : Parameter → Plane → ℝ
  gain : ℝ
  gain_pos : 0 < gain
  smooth : ∀ z, ContDiff ℝ ∞ (F z)
  positive : ∀ z x, 0 < F z x
  integrable : ∀ z, Integrable (F z)
  probability : ∀ z, IsProbabilityMeasure (densityLaw (F z))
  depth_eq : ∀ z x, depth (densityLaw (F z)) x = depth (densityLaw (F origin)) x
  relative : ∀ z x, |F z x - F origin x| ≤ ε * F origin x
  moments : ∀ z i j, i+j ≤ k → Integrable (monomial i j) (densityLaw (F z)) ∧
    (∫ x, monomial i j x ∂densityLaw (F z)) = ∫ x, monomial i j x ∂densityLaw (F origin)
  readout : ∀ z, (densityLaw (F z)).real H = 1/2 + gain * (z 0 : ℝ)
  affine : ∀ z w v : Parameter, ∀ r : ℝ,
    (∀ n, (v n:ℝ) = r * (z n:ℝ) + (1-r) * (w n:ℝ)) →
      ∀ x, F v x = r * F z x + (1-r) * F w x
  law_injective : Function.Injective (fun z => densityLaw (F z))
  embedding : Topology.IsEmbedding (inL1 F integrable)

/-- Planar Hilbert cube with readout at the diagonal bisector. -/
theorem planar_cube_bisector (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    Nonempty (CubeLaw k ε (lowerCut (-1,0))) := by
  let e := min ε (1/48)
  obtain ⟨P⟩ := profiles_exist k (e:=e) (by unfold e; positivity)
  have h : e ≤ 1/48 := min_le_right _ _
  have h' : e ≤ 1/2 := by linarith
  refine ⟨⟨P.density, P.gain 0, P.pos 0, P.density_smooth, P.density_pos h',
    P.density_integrable, P.probability h', ?_, ?_, ?_, ?_, P.affine, P.law_injective h', ?_⟩⟩
  · intro z x; rw [P.at_origin]; exact (P.depth_eq h z x).symm
  · intro z x
    rw [P.at_origin,Profiles.density,add_sub_cancel_left]
    exact (P.delta_bound z x).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (positive_baseline k x).le)
  · intro z i j hij
    obtain ⟨hi,hv⟩ := P.moments z i j hij
    refine ⟨law_integrability (P.density_smooth z).continuous (fun x => (P.density_pos h' z x).le) _ hi,?_⟩
    rw [P.at_origin,integral_density (P.density_smooth z).continuous (fun x => (P.density_pos h' z x).le),
      integral_density (smooth_baseline k).continuous (fun x => (positive_baseline k x).le)]
    exact hv
  · intro z
    simpa only [P.first,baseline_bisect] using P.readout h' z 0
  · refine embedding_of_dominated _ _ (fun z => (P.density_smooth z).continuous) P.continuous_eval
      (fun _ _ hk => P.law_injective h' (congrArg densityLaw hk)) ((baseline_integrable k).const_mul 2) ?_
    intro z x
    rw [Real.norm_of_nonneg (P.density_pos h' z x).le]
    unfold Profiles.density
    nlinarith [positive_baseline k x,(abs_le.mp (P.delta_bound z x)).2]
end FiniteMomentLaw
