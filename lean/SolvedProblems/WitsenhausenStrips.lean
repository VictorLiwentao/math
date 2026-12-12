module
public import SolvedProblems.WitsenhausenRoundingCost

/-! Area control when breakpoints move. Overlapping exceptional strips are allowed. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {a b : ℝ → ℝ} {R δ ε : ℝ} {k : ℕ}

theorem cdf_one (x : ℝ) : cdf x ≤ 1 := by
  simp [cdf]

theorem strip_area (hr : 0 ≤ R) (ha : Measurable a) (hb : Measurable b)
    (ma : MonotoneOn a (Icc (-R) R)) (mb : MonotoneOn b (Icc (-R) R))
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (x : Fin k → ℝ)
    (he : ∀ t ∈ Icc (-R) R, (∀ i, δ < |t - x i|) → |a t - b t| ≤ ε) :
    (∫ s, |encode R a s - encode R b s| ∂normal) ≤ 2*R*ε + k*(2*δ) := by
  let I := Icc (-R) R
  let S := fun i => Icc (x i - δ) (x i + δ)
  let F := fun i => (S i).indicator (fun _ => (1:ℝ))
  have hi (i : Fin k) : Integrable (F i) (volume.restrict I) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have hu (i : Fin k) : (∫ t in I, F i t) ≤ 2*δ := by
    unfold F
    rw [integral_indicator (show MeasurableSet (S i) from measurableSet_Icc),
      Measure.restrict_restrict measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
    have h := measureReal_mono (μ := volume) (inter_subset_left (s := S i) (t := I))
      (by unfold S; rw [Real.volume_Icc]; finiteness)
    apply h.trans
    rw [show S i = Icc _ _ from rfl,Real.volume_real_Icc]
    exact max_le (by linarith) (by positivity)
  have hh : Integrable (fun t => ∑ i, F i t) (volume.restrict I) :=
    integrable_finsetSum _ (fun i _ => hi i)
  rw [area ha hb ma mb]
  have htot : Integrable (fun t => ε + ∑ i, F i t) (volume.restrict I) :=
    (integrable_const ε).add hh
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) htot ?_)
  · rw [integral_add (integrable_const ε) hh,setIntegral_const,smul_eq_mul,
      integral_finsetSum _ (fun i _ => hi i)]
    have hI : volume.real I = 2*R := by
      rw [show I = Icc _ _ from rfl,Real.volume_real_Icc,max_eq_left (by linarith)]
      ring
    rw [hI]
    apply add_le_add le_rfl
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  apply (ae_restrict_mem measurableSet_Icc).mono
  intro t ht
  have hn (i : Fin k) (_ : i ∈ Finset.univ) : 0 ≤ F i t :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : ∀ i, δ < |t - x i|
  · exact ((cdf_lipschitz _ _).trans (he t ht h)).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg hn))
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hmem : t ∈ S i := by
    obtain ⟨hl,hu⟩ := abs_le.mp hi
    exact ⟨by linarith,by linarith⟩
  have hv : F i t = 1 := Set.indicator_of_mem hmem _
  have h₁ : |cdf (a t) - cdf (b t)| ≤ 1 := by
    have hp (y : ℝ) : 0 ≤ cdf y := measureReal_nonneg
    exact abs_le.mpr ⟨by linarith [hp (a t),cdf_one (b t)],by linarith [hp (b t),cdf_one (a t)]⟩
  exact h₁.trans (hv.ge.trans ((Finset.single_le_sum hn (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left hε)))

theorem strip_squared (hr : 0 ≤ R) (ha : Measurable a) (hb : Measurable b)
    (ma : MonotoneOn a (Icc (-R) R)) (mb : MonotoneOn b (Icc (-R) R))
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (x : Fin k → ℝ)
    (he : ∀ t ∈ Icc (-R) R, (∀ i, δ < |t - x i|) → |a t - b t| ≤ ε) :
    (∫ s, (encode R a s - encode R b s)^2 ∂normal) ≤ 2*R*(2*R*ε + k*(2*δ)) := by
  have hi : Integrable (fun s => |encode R a s - encode R b s|) normal :=
    ((encode_Lp hr a).sub (encode_Lp hr b)).integrable (by norm_num) |>.abs
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul (2*R))
    (ae_of_all _ fun s => ?_))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (strip_area hr ha hb ma mb hδ hε x he) (by positivity)
  change _ ≤ 2*R*|encode R a s - encode R b s|
  rw [←sq_abs,sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨hl,hu⟩ := encode_mem hr a s
  obtain ⟨hl',hu'⟩ := encode_mem hr b s
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Witsenhausen.Score.Search
