import DMM.LineWeak
import Mathlib.Geometry.Manifold.SmoothApprox

/-! Order-zero actions associated with compactly supported densities.
They are determined on continuous weights supported in the test
domain by their values on smooth tests there. -/
noncomputable section
namespace DMM.BT
open Filter Topology MeasureTheory Set Function

structure EntryAction (K : Set Patch) (A : (Patch → ℂ) → ℂ) : Prop where
  add : ∀ f g, onK K f → onK K g → A (f + g) = A f + A g
  smul : ∀ (k : ℂ) f, onK K f → A (k • f) = k * A f
  bound : ∃ M : ℝ, ∀ f, onK K f → ∀ c : ℝ, 0 ≤ c → (∀ x ∈ K, ‖f x‖ ≤ c) → ‖A f‖ ≤ M*c

theorem weak_action {K : Set Patch} (hk : IsCompact K) {d : ℕ → Patch → ℂ}
    (hi : ∀ n, Integrable (d n) volume) (hs : ∀ n x, x ∉ K → d n x = 0)
    {M : ℝ} (hb : ∀ n, (∫ x, ‖d n x‖) ≤ M) : EntryAction K (weak d) := by
  have H := weak_spec hk hi hs hb
  refine ⟨?_,?_,M,fun f hf => (H f hf).2.2⟩
  · intro f g hf hg
    have hfg : onK K (f+g) := fun x hx => (hf x hx).add (hg x hx)
    apply tendsto_nhds_unique (H _ hfg).2.1
    apply ((H _ hf).2.1.add (H _ hg).2.1).congr'
    apply Eventually.of_forall
    intro n
    simp only [Pi.add_apply,mul_add,integral_add ((H f hf).1 n) ((H g hg).1 n)]
  · intro k f hf
    have hkf : onK K (k • f) := fun x hx => (hf x hx).const_smul k
    apply tendsto_nhds_unique (H _ hkf).2.1
    apply ((H _ hf).2.1.const_mul k).congr'
    apply Eventually.of_forall
    intro n
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (d n _) k,integral_const_mul]

lemma EntryAction.limit {K : Set Patch} {A : (Patch → ℂ) → ℂ} (ha : EntryAction K A)
    {w : Patch → ℂ} (hw : Continuous w) {v : ℕ → Patch → ℂ} (hv : ∀ n, Continuous (v n))
    (he : ∀ n x, dist (v n x) (w x) < 1/((n:ℝ)+1)) :
    Tendsto (fun n => A (v n)) atTop (𝓝 (A w)) := by
  obtain ⟨M,hM⟩ := ha.bound
  have h (n : ℕ) : dist (A (v n)) (A w) ≤ M * (1/((n:ℝ)+1)) := by
    have hf : onK K (v n - w) := fun _ _ => ((hv n).sub hw).continuousAt
    have eq := ha.add _ _ hf (fun x _ => hw.continuousAt)
    rw [sub_add_cancel] at eq
    rw [dist_eq_norm,sub_eq_iff_eq_add.mpr eq]
    exact hM _ hf _ (by positivity) fun x _ => by rw [Pi.sub_apply,← dist_eq_norm]; exact (he n x).le
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) h
    (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M)

theorem EntryAction.unique {K U : Set Patch} (_hk : IsCompact K) (_ho : IsOpen U) (_hu : U ⊆ K)
    {A B : (Patch → ℂ) → ℂ} (ha : EntryAction K A) (hb : EntryAction K B)
    (e : ∀ ψ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → A ψ = B ψ)
    (w : Patch → ℂ) (hw : Continuous w) (hs : HasCompactSupport w)
    (h : tsupport w ⊆ U) : A w = B w := by
  choose v hv he hvw using fun n : ℕ =>
    hw.exists_contDiff_approx 2 (continuous_const (y := 1/((n:ℝ)+1))) (fun _ => by positivity)
  have hc (n : ℕ) := (hv n).continuous
  apply tendsto_nhds_unique (ha.limit hw hc he)
  refine (hb.limit hw hc he).congr' (Eventually.of_forall fun n => ?_)
  have sub : tsupport (v n) ⊆ tsupport w := closure_mono (hvw n)
  exact (e _ (hv n) (HasCompactSupport.of_support_subset_isCompact hs
    ((subset_tsupport _).trans sub)) (sub.trans h)).symm

end DMM.BT
