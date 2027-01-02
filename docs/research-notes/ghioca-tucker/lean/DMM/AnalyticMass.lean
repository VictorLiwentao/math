import DMM.AnalyticCurrent
import DMM.LineStagePositive

/-! A uniform local mass bound for every entry of the positive Hessians.
The diagonal entries have bounded integrals against a cutoff by weak
convergence. Rank one gives a direct bound on each off-diagonal entry. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

lemma gram_bound (u v : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖u * conj v * (r:ℂ)‖ ≤ (u * conj u * (r:ℂ)).re + (v * conj v * (r:ℂ)).re := by
  rw [norm_mul,norm_mul,norm_conj,norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
    mul_conj,mul_conj,← ofReal_mul,← ofReal_mul,ofReal_re,ofReal_re,
    normSq_eq_norm_sq,normSq_eq_norm_sq,← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖u‖-‖v‖)]) hr

structure PositiveAt (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch) : Prop where
  sm : SmoothAt t p x
  bound : ∀ (n : ℕ) (a b : Patch), ‖hess (stageValue t p n) a b x‖ ≤
    (hess (stageValue t p n) a a x).re + (hess (stageValue t p n) b b x).re

theorem positive_eventually (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∀ᶠ y in 𝓝 x, PositiveAt t p y := by
  obtain ⟨j,c,hc⟩ := chart_data h ht hp
  filter_upwards [hc.eventually_nhds,smooth_eventually h ht hp] with y hy hm
  refine ⟨hm,?_⟩
  intro n a b
  let z := target t p j
  let V := Complex.ofReal ∘ lineStage j n
  let r := (curvature V (z y)).re / 5
  have hr : 0 ≤ r := div_nonneg (lineStage_nonneg j n (z y)) (by norm_num)
  have hv : ContDiff ℝ 2 V := Complex.ofRealCLM.contDiff.comp (lineStage_smooth j n)
  have e (u v : Patch) :
      hess (stageValue t p n) u v y = grad z u y * conj (grad z v y) * (r:ℂ) := by
    have he : ∀ᶠ w in 𝓝 y, 5 * stageValue t p n w = ((c w).re:ℂ) + V (z w) :=
      hy.mono (fun w hw => hw.2.2.2 n)
    have hy' := hy.self_of_nhds
    rw [hess_chart hy'.2.1 hy'.1 hv he]
    simp only [r,ofReal_div,ofReal_ofNat,
      conj_eq_iff_re.mp (curvature_real hv (fun w => conj_ofReal _) (z y))]
    ring
  rw [e,e,e]
  exact gram_bound _ _ hr

def entry (t : Patch → ℂ) (p : Patch → Point ℂ) (χ : Patch → ℝ)
    (a b : Patch) (n : ℕ) (x : Patch) :=
  hess (stageValue t p n) a b x * (χ x:ℂ)

variable {χ : Patch → ℝ}

lemma cs_sub (χ : Patch → ℝ) : tsupport (Complex.ofReal ∘ χ) ⊆ tsupport χ :=
  tsupport_comp_subset (g := Complex.ofReal) ofReal_zero χ

lemma cs_compact (hs : HasCompactSupport χ) : HasCompactSupport (Complex.ofReal ∘ χ) :=
  HasCompactSupport.of_support_subset_isCompact hs ((subset_tsupport _).trans (cs_sub χ))

variable (hp : ∀ y ∈ tsupport χ, PositiveAt t p y)
    (hχ : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ)
include hp hχ hs

lemma entry_integrable (a b : Patch) (n : ℕ) : Integrable (entry t p χ a b n) volume :=
  local_product (fun y hy => hess_cont ((hp y (cs_sub χ hy)).sm.smooth n) a b)
    (continuous_ofReal.comp hχ.continuous) (cs_compact hs)

lemma entry_bound (a b : Patch) : ∃ M : ℝ, ∀ n, ‖∫ x, entry t p χ a b n x‖ ≤ M := by
  have hl := smooth_limit (fun y hy => (hp y (cs_sub χ hy)).sm)
    (Complex.ofRealCLM.contDiff.comp hχ) (cs_compact hs) a b
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hl.cauchySeq.isBounded_range
  exact ⟨M,fun n => hM _ (mem_range_self n)⟩

lemma mass_bound (hn : ∀ y, 0 ≤ χ y) (a b : Patch) :
    ∃ M : ℝ, ∀ n, (∫ x, ‖entry t p χ a b n x‖) ≤ M := by
  obtain ⟨A,hA⟩ := entry_bound hp hχ hs a a
  obtain ⟨B,hB⟩ := entry_bound hp hχ hs b b
  refine ⟨A+B,fun n => ?_⟩
  have hi (u v : Patch) := entry_integrable hp hχ hs u v n
  have hj (u : Patch) : Integrable (fun x => (entry t p χ u u n x).re) volume :=
    Complex.reCLM.integrable_comp (hi u u)
  have h (u : Patch) : (∫ x, (entry t p χ u u n x).re) =
      (∫ x, entry t p χ u u n x).re := Complex.reCLM.integral_comp_comm (hi u u)
  refine le_trans (b := ∫ x, (entry t p χ a a n x).re + (entry t p χ b b n x).re) ?_ ?_
  · apply integral_mono (hi a b).norm ((hj a).add (hj b))
    intro x
    by_cases hx : x ∈ tsupport χ
    · simp only [Pi.add_apply,entry,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x),
        mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,← add_mul]
      exact mul_le_mul_of_nonneg_right ((hp x hx).bound n a b) (hn x)
    · have e : χ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
      simp [entry,e]
  · rw [integral_add (hj a) (hj b),h,h]
    exact add_le_add ((re_le_norm _).trans (hA n)) ((re_le_norm _).trans (hB n))

end DMM.BT
