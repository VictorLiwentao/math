module

public import Kalton.Directed

/-! # The moving-level argument

The finite-level part and the tail part of the interchange are separated.
There are two applications, first with the second argument fixed, and
then with this argument varying weakly along a second ultrafilter.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [SeparableSpace E] [SeparableSpace (Dual E)]

lemma lower_limit (U : UF) {f : ℕ → ℝ} (hf : Bnd f)
    (A : ℕ → ℕ → ℝ) (L : ℕ → ℝ) {a : ℝ}
    (hmin : ∀ i r, (∀ n, r ≤ A n i) → r ≤ f i)
    (hconv : ∀ n, Tendsto (A n) U.toFilter (𝓝 (L n))) (ha : ∀ n, a ≤ L n)
    (htail : ∀ r < a, ∃ N : ℕ, ∀ᶠ i in U.toFilter, ∀ n ≥ N, r ≤ A n i) :
    a ≤ ul U f := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨N, hN⟩ := htail r hr
  have hp : ∀ᶠ i in U.toFilter, ∀ n ∈ Set.Iio N, r ≤ A n i := by
    rw [eventually_all_finite (Set.finite_Iio N)]
    exact fun n _ => (hconv n).eventually_const_le (hr.trans_le (ha n))
  apply ge_of_tendsto (ulim U hf)
  filter_upwards [hp, hN] with i hi hi'
  exact hmin i _ (fun n => (lt_or_ge n N).elim (hi n) (hi' n))

variable {x y : ℕ → E} {b : E} {U V : UF}

lemma bounded_level (hx : Bnd x) (n : ℕ) (v : E) : Bnd (fun i => level n (x i) v) := by
  obtain ⟨R, hr⟩ := hx
  exact bnd_between (fun _ => level_nonneg _ _ _) (fun i =>
    (level_bound _ _ _).trans (add_le_add (hr i) (le_refl ‖v‖)))

lemma bounded_direct (hx : Bnd x) (v : E) : Bnd (fun i => direct (x i) v) := by
  obtain ⟨R, hr⟩ := hx
  exact bnd_between (fun _ => direct_nonneg _ _) (fun i =>
    ((direct_norm _ _).trans (norm_sub_le _ _)).trans (add_le_add (hr i) (le_refl ‖v‖)))

lemma bounded_outer (hx : Bnd x) (hy : Bnd y) (U : UF) :
    Bnd (fun j => ul U (fun i => direct (x i) (y j))) := by
  obtain ⟨R, hr⟩ := hx
  obtain ⟨S, hs⟩ := hy
  have hm : ∀ j, 0 ≤ ul U (fun i => direct (x i) (y j)) ∧
      ul U (fun i => direct (x i) (y j)) ≤ R+S :=
    fun j => ul_mem U (fun _ => direct_nonneg _ _) (fun i =>
      ((direct_norm _ _).trans (norm_sub_le _ _)).trans (add_le_add (hr i) (hs j)))
  exact bnd_between (fun j => (hm j).1) (fun j => (hm j).2)

lemma direct_ul_le (hx : Bnd x) (U : UF) (v : E) (n : ℕ) :
    ul U (fun i => direct (x i) v) ≤ ul U (fun i => level n (x i) v) :=
  ul_mono _ (bounded_direct hx v) (bounded_level hx n v) fun _ => direct_le n _ _

/-- For fixed v one may take the level infimum after the ultralimit. -/
lemma le_direct_ul (hx : Bnd x) (U : UF) (v : E) {a : ℝ}
    (ha : ∀ n, a ≤ ul U (fun i => level n (x i) v)) :
    a ≤ ul U (fun i => direct (x i) v) := by
  refine lower_limit U (bounded_direct hx v) (fun n i => level n (x i) v) _
    (fun _ _ h => le_ciInf h) (fun n => ulim U (bounded_level hx n v)) ha ?_
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (level_approx v (show 0 < (a-r)/3 by linarith))
  refine ⟨N, ?_⟩
  have he := (ulim U (bounded_level hx N v)).eventually_const_le
    (show r + 2 * ((a-r)/3) < ul U (fun i => level N (x i) v) by linarith [ha N])
  filter_upwards [he] with i hi n hn
  linarith [abs_le.mp (hN N le_rfl (x i)), abs_le.mp (hN n hn (x i))]

/-- Only finitely many dual evaluations of the second variable occur at a fixed level. -/
lemma level_weak (hx : Bnd x) (U : UF) (hw : WeakLim V y b) (n : ℕ) :
    Tendsto (fun j => ul U (fun i => level n (x i) (y j))) V.toFilter
      (𝓝 (ul U (fun i => level n (x i) b))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : ∀ᶠ j in V.toFilter, ∀ C ∈ layer E n, |rep n C (y j) - rep n C b| ≤ ε/2 := by
    rw [eventually_all_finite (layer_finite n)]
    intro C _
    exact (Metric.tendsto_nhds.mp (hw (rep n C)) _ (half_pos hε)).mono
      fun j hj => (Real.dist_eq _ _ ▸ hj.le)
  filter_upwards [hp] with j hj
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨le_of_tendsto_of_tendsto' (ulim U (bounded_level hx n (y j)))
      ((ulim U (bounded_level hx n b)).add_const _) (fun i => level_sub _ _ _ hj),
    le_of_tendsto_of_tendsto' (ulim U (bounded_level hx n b))
      ((ulim U (bounded_level hx n (y j))).add_const _) (fun i =>
        level_sub _ _ _ (fun C hc => (abs_sub_comm _ _).trans_le (hj C hc)))⟩

/-- A single weak-star limit of norming functionals supports all levels.
The chosen cells can depend on n and need no common large set of indices. -/
lemma support (hx : Bnd x) (U : UF) (b : E) :
    ∃ h : Dual E, ∀ n, ∃ C ∈ layer E n, h ∈ C ∧ ∀ v : E,
      ul U (fun i => direct (x i) b) + h b - rep n C v ≤ ul U (fun i => level n (x i) v) := by
  choose f hf he using fun i => normer (x i - b)
  obtain ⟨h, _, hh⟩ := dual_limit U hf
  refine ⟨h, fun n => ?_⟩
  obtain ⟨C, hc, hC⟩ := finite_choice U (layer_finite n) (fun C i => f i ∈ C)
    fun i => layer_cover n (hf i)
  refine ⟨C, hc, (layer_valid hc).closed hh hC, fun v => ?_⟩
  apply le_of_tendsto_of_tendsto (((ulim U (bounded_direct hx b)).add (hh b)).sub_const _)
    (ulim U (bounded_level hx n v))
  filter_upwards [hC] with i hi
  have hfi := he i
  rw [map_sub] at hfi
  have ht := (le_abs_self _).trans (le_level hc hi (x i) v)
  linarith [direct_norm (x i) b]

/-- Uniform lower estimate on moving levels. -/
lemma support_tail (hx : Bnd x) (U : UF) (hy : Bnd y) (hw : WeakLim V y b)
    (r : ℝ) (hr : r < ul U (fun i => direct (x i) b)) :
    ∃ N : ℕ, ∀ᶠ j in V.toFilter, ∀ n ≥ N, r ≤ ul U (fun i => level n (x i) (y j)) := by
  obtain ⟨h, hh⟩ := support hx U b
  obtain ⟨R, hR⟩ := hy
  have hr' : 0 < R + 1 := by linarith [norm_nonneg (y 0), hR 0]
  let ε := (ul U (fun i => direct (x i) b) - r) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hr)
  obtain ⟨N, hn⟩ := eventually_atTop.mp (rep_norm h (div_pos hε hr'))
  refine ⟨N, ?_⟩
  filter_upwards [(hw h).eventually_le_const (show h b < h b + ε by linarith)] with j hj n hN
  obtain ⟨C, hc, h', hv⟩ := hh n
  have hp : ‖(rep n C - h) (y j)‖ ≤ ε :=
    calc
      _ ≤ (ε / (R+1)) * ‖y j‖ := (rep n C - h).le_of_opNorm_le (hn n hN C hc h') _
      _ ≤ (ε / (R+1)) * (R+1) := mul_le_mul_of_nonneg_left (by linarith [hR j])
        (div_pos hε hr').le
      _ = ε := div_mul_cancel₀ _ hr'.ne'
  change ‖rep n C (y j) - h (y j)‖ ≤ ε at hp
  rw [Real.norm_eq_abs] at hp
  unfold ε at *
  linarith [hv (y j), abs_le.mp hp]

theorem moving_level (hx : Bnd x) (U : UF) (hy : Bnd y) (hw : WeakLim V y b) :
    ul V (fun j => ul U (fun i => direct (x i) (y j))) = ul U (fun i => direct (x i) b) := by
  apply le_antisymm
  · apply le_direct_ul hx
    intro n
    exact le_of_tendsto_of_tendsto' (ulim V (bounded_outer hx hy U)) (level_weak hx U hw n)
      fun _ => direct_ul_le hx U _ n
  · exact lower_limit V (bounded_outer hx hy U)
      (fun n j => ul U (fun i => level n (x i) (y j))) _
      (fun j _ => le_direct_ul hx U (y j)) (level_weak hx U hw) (direct_ul_le hx U b)
      (support_tail hx U hy hw)

theorem direct_weak (u : E) (hy : Bnd y) (hw : WeakLim V y b) :
    ul V (fun j => direct u (y j)) = direct u b := by
  simpa using moving_level (bnd_const u) V hy hw

theorem direct_stable (r : Reflexive E) (hx : Bnd x) (hy : Bnd y) (U V : UF) :
    ul U (fun i => ul V (fun j => direct (x i) (y j))) =
    ul V (fun j => ul U (fun i => direct (x i) (y j))) := by
  obtain ⟨a, ha⟩ := r.weak_limit V hy
  rw [moving_level hx U hy ha]
  exact congrArg (ul U) (funext fun i => direct_weak (x i) hy ha)

end Kalton
