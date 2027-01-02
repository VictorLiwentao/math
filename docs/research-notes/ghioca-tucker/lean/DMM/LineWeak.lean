import DMM.AnalyticLimit
import DMM.AnalyticParts
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Weak limits along a fixed ultrafilter. A common L¹ bound on a
compact set gives a simultaneous bounded pairing against every weight
continuous at the points of that set, regardless of the weight outside. -/
noncomputable section
namespace DMM.BT
open Filter Topology MeasureTheory Set

def onK (K : Set Patch) (f : Patch → ℂ) := ∀ x ∈ K, ContinuousAt f x

def weak (d : ℕ → Patch → ℂ) (w : Patch → ℂ) : ℂ :=
  limUnder (Filter.hyperfilter ℕ : Filter ℕ) (fun n => ∫ x, d n x * w x)

theorem weak_spec {K : Set Patch} (hk : IsCompact K) {d : ℕ → Patch → ℂ}
    (hi : ∀ n, Integrable (d n) volume) (hs : ∀ n x, x ∉ K → d n x = 0)
    {M : ℝ} (hb : ∀ n, (∫ x, ‖d n x‖) ≤ M) (w : Patch → ℂ) (hw : onK K w) :
    (∀ n, Integrable (fun x => d n x * w x) volume) ∧
    Tendsto (fun n => ∫ x, d n x * w x) (Filter.hyperfilter ℕ : Filter ℕ)
      (𝓝 (weak d w)) ∧
    ∀ c : ℝ, 0 ≤ c → (∀ x ∈ K, ‖w x‖ ≤ c) → ‖weak d w‖ ≤ M*c := by
  classical
  have hc : ContinuousOn w K := fun x hx => (hw x hx).continuousWithinAt
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn hc
  let c := max r 0
  have cp : 0 ≤ c := le_max_right _ _
  have cb (x) (hx : x ∈ K) : ‖w x‖ ≤ c := (hr x hx).trans (le_max_left _ _)
  have hiw (n) : Integrable (fun x => d n x * w x) volume := by
    let v := K.piecewise w (fun _ => 0)
    have hv : Measurable v := hc.measurable_piecewise continuous_const.continuousOn
      hk.isClosed.measurableSet
    have hvc (x : Patch) : ‖v x‖ ≤ c := by
      by_cases hx : x ∈ K
      · simpa only [v,piecewise_eq_of_mem _ _ _ hx] using cb x hx
      · simpa [v,hx] using cp
    have eq : (fun x => d n x * w x) = (fun x => d n x * v x) := by
      funext x
      by_cases hx : x ∈ K
      · simp [v,hx]
      · rw [hs n x hx,zero_mul,zero_mul]
    rw [eq]
    exact (hi n).mul_bdd hv.aestronglyMeasurable (Eventually.of_forall hvc)
  let A := fun n => ∫ x, d n x * w x
  have bound (b : ℝ) (bp : 0 ≤ b) (bc : ∀ x ∈ K, ‖w x‖ ≤ b) (n : ℕ) :
      ‖A n‖ ≤ M*b := by
    calc
      _ ≤ ∫ x, ‖d n x‖ * b := by
        apply norm_integral_le_of_norm_le ((hi n).norm.mul_const b)
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ K
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (bc x hx) (norm_nonneg _)
        · simp [hs n x hx]
      _ ≤ M*b := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hb n) bp
  let F := Filter.hyperfilter ℕ
  have mem : Metric.closedBall (0:ℂ) (M*c) ∈ Ultrafilter.map A F := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ n in (F : Filter ℕ), A n ∈ Metric.closedBall (0:ℂ) (M*c)
    exact Eventually.of_forall fun n => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact bound c cp cb n
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ mem
  have tend : Tendsto A (F : Filter ℕ) (𝓝 z) := hz
  have e : weak d w = z := tend.limUnder_eq
  rw [e]
  refine ⟨hiw,tend,fun b bp bc => ?_⟩
  exact le_of_tendsto tend.norm (Eventually.of_forall (bound b bp bc))

end DMM.BT
