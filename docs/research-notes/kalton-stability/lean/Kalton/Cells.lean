module

public import Kalton.Basic

/-! # Dual covers

Instead of minimizing a weighted potential on each cell, we require the
representative to meet as many *initial* closed-ball constraints as are
simultaneously consistent. When the cells shrink about a fixed h, eventually
h witnesses consistency of any prescribed finite prefix. Singleton children
preserve old representatives.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Region (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := Set (Dual X)

structure Valid (C : Region E) : Prop where
  inhabited : C.Nonempty
  unit : ∀ h ∈ C, ‖h‖ ≤ 1
  closed : ∀ {U : UF} {s : ℕ → Dual E} {g : Dual E},
    WeakStarLim U s g → (∀ᶠ i in U.toFilter, s i ∈ C) → g ∈ C

lemma valid_unit : Valid {h : Dual E | ‖h‖ ≤ 1} where
  inhabited := ⟨0, by simp⟩
  unit _ h := h
  closed := by
    intro U s g ht hs
    apply g.opNorm_le_bound zero_le_one
    intro v
    exact le_of_tendsto (ht v).norm (hs.mono fun i hi => (s i).le_of_opNorm_le hi _)

lemma valid_single {h : Dual E} (hh : ‖h‖ ≤ 1) : Valid ({h} : Region E) where
  inhabited := Set.singleton_nonempty _
  unit := by simpa
  closed := by
    intro U s g ht hs
    change g = h
    apply ContinuousLinearMap.ext
    intro v
    apply tendsto_nhds_unique (ht v)
    refine tendsto_const_nhds.congr' ?_
    exact hs.mono fun i hi => by dsimp only; rw [show s i = h from hi]

lemma Valid.slab {C : Region E} (hc : Valid C) (z : E) (a : ℝ)
    (hn : (C ∩ {h : Dual E | |h z - a| ≤ 1}).Nonempty) :
    Valid (C ∩ {h : Dual E | |h z - a| ≤ 1}) where
  inhabited := hn
  unit h hh := hc.unit h hh.1
  closed := by
    intro U s g ht hs
    exact ⟨hc.closed ht (hs.mono fun _ hi => hi.1),
      le_of_tendsto ((ht z).sub_const a).abs (hs.mono fun _ hi => hi.2)⟩

section Choose

variable [SeparableSpace (Dual E)]

def test (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (Dual X)]
    (j : ℕ) : Region X :=
  let q := denseSeq (Dual X × ℝ) j
  {f | ‖f - q.1‖ ≤ |q.2|}

def meets (C : Region E) (j : ℕ) : Prop := ∃ f ∈ C, f ∈ test E j

def Pass (C : Region E) (k : ℕ) (f : Dual E) : Prop :=
  ∀ j < k, meets C j → f ∈ test E j

lemma exists_pick (C : Region E) (n : ℕ) : ∃ g : Dual E, C.Nonempty →
    g ∈ C ∧ ∀ k ≤ n, (∃ f ∈ C, Pass C k f) → Pass C k g := by
  classical
  by_cases hc : C.Nonempty
  · let P := fun k => ∃ f ∈ C, Pass C k f
    have hp : P 0 := ⟨hc.choose, hc.choose_spec, by intro j hj; omega⟩
    obtain ⟨g, hg, hg'⟩ := Nat.findGreatest_spec (Nat.zero_le n) hp
    exact ⟨g, fun _ => ⟨hg, fun k hk hq j hj =>
      hg' j (lt_of_lt_of_le hj (Nat.le_findGreatest hk hq))⟩⟩
  · exact ⟨0, fun h => (hc h).elim⟩

def rep (n : ℕ) (C : Region E) : Dual E := (exists_pick C n).choose

lemma rep_mem {C : Region E} (hc : Valid C) (n : ℕ) : rep n C ∈ C :=
  ((exists_pick C n).choose_spec hc.inhabited).1

lemma small_test (h : Dual E) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, h ∈ test E j ∧ ∀ f ∈ test E j, ‖f - h‖ ≤ ε := by
  obtain ⟨j, hj⟩ := (denseRange_denseSeq (Dual E × ℝ)).exists_dist_lt (h, ε / 4)
    (show 0 < ε / 8 by positivity)
  let q := denseSeq (Dual E × ℝ) j
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hj
  change ‖h - q.1‖ < ε / 8 ∧ |ε / 4 - q.2| < ε / 8 at hj
  have ht := abs_lt.mp hj.2
  have ha : |q.2| = q.2 := abs_of_pos (by linarith)
  refine ⟨j, ?_, ?_⟩
  · change ‖h - q.1‖ ≤ |q.2|
    linarith
  · intro f hf
    change ‖f - q.1‖ ≤ |q.2| at hf
    linarith [norm_sub_le_norm_sub_add_norm_sub f q.1 h, norm_sub_rev q.1 h]

end Choose

variable [SeparableSpace E] [SeparableSpace (Dual E)]

omit [SeparableSpace E] [SeparableSpace (Dual E)] in
lemma scalar_cover (z : E) : ∃ t : Set ℝ, t.Finite ∧
    ∀ h : Dual E, ‖h‖ ≤ 1 → ∃ a ∈ t, |h z - a| ≤ 1 := by
  obtain ⟨t, _, ht, hu⟩ := (isCompact_Icc (a := -‖z‖) (b := ‖z‖)).finite_cover_balls
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨t, ht, fun h hh => ?_⟩
  obtain ⟨a, ha, h'⟩ := Set.mem_iUnion₂.mp (hu (abs_le.mp (unit_bound hh z)))
  exact ⟨a, ha, by simpa only [Metric.mem_ball, Real.dist_eq] using
    (show dist (h z) a ≤ 1 from le_of_lt h')⟩

def children (n : ℕ) (C : Region E) : Set (Region E) :=
  let z := denseSeq E n
  let t := (scalar_cover z).choose
  insert {rep n C} (((fun a => C ∩ {h : Dual E | |h z - a| ≤ 1}) '' t) ∩
    {D : Region E | D.Nonempty})

def layer (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    [SeparableSpace (Dual X)] : ℕ → Set (Region X)
  | 0 => {{h : Dual X | ‖h‖ ≤ 1}}
  | n+1 => ⋃ C ∈ layer X n, children n C

lemma layer_finite (n : ℕ) : (layer E n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    rw [layer]
    apply ih.biUnion
    intro C _
    exact (((scalar_cover (denseSeq E n)).choose_spec.1.image _).inter_of_left _).insert _

lemma child_info {C D : Region E} {n : ℕ} (hc : Valid C) (hd : D ∈ children n C) :
    Valid D ∧ D ⊆ C ∧
    ∀ f ∈ D, ∀ g ∈ D, |f (denseSeq E n) - g (denseSeq E n)| ≤ 2 := by
  rcases hd with rfl | ⟨⟨a, _, rfl⟩, hn⟩
  · refine ⟨valid_single (hc.unit _ (rep_mem hc n)),
      Set.singleton_subset_iff.mpr (rep_mem hc n), ?_⟩
    simp
  · refine ⟨hc.slab _ a hn, Set.inter_subset_left, ?_⟩
    intro f hf g hg
    have ha : |f (denseSeq E n) - a| ≤ 1 := hf.2
    have hb : |g (denseSeq E n) - a| ≤ 1 := hg.2
    exact abs_le.mpr (by
      constructor <;> linarith [abs_le.mp ha, abs_le.mp hb])

lemma layer_valid {n : ℕ} {C : Region E} (hc : C ∈ layer E n) : Valid C := by
  induction n generalizing C with
  | zero =>
    rw [layer, Set.mem_singleton_iff] at hc
    rw [hc]
    exact valid_unit
  | succ n ih =>
    rw [layer] at hc
    obtain ⟨D, hd, h⟩ := Set.mem_iUnion₂.mp hc
    exact (child_info (ih hd) h).1

lemma layer_child {n : ℕ} {C : Region E} (hc : C ∈ layer E n) {f : Dual E} (hf : f ∈ C) :
    ∃ D ∈ layer E (n+1), f ∈ D ∧ D ⊆ C := by
  obtain ⟨a, ha, ha'⟩ := (scalar_cover (denseSeq E n)).choose_spec.2 f ((layer_valid hc).unit _ hf)
  let D := C ∩ {h : Dual E | |h (denseSeq E n) - a| ≤ 1}
  have hd : f ∈ D := ⟨hf, ha'⟩
  refine ⟨D, ?_, hd, Set.inter_subset_left⟩
  rw [layer]
  exact Set.mem_iUnion₂.mpr ⟨C, hc, Or.inr ⟨⟨a, ha, rfl⟩, ⟨f, hd⟩⟩⟩

lemma layer_cover (n : ℕ) {f : Dual E} (hf : ‖f‖ ≤ 1) : ∃ C ∈ layer E n, f ∈ C := by
  induction n with
  | zero => exact ⟨_, Set.mem_singleton _, hf⟩
  | succ n ih =>
    obtain ⟨C, hc, h⟩ := ih
    obtain ⟨D, hd, hd', _⟩ := layer_child hc h
    exact ⟨D, hd, hd'⟩

lemma layer_finer {n m : ℕ} (hle : n ≤ m) {C : Region E} (hc : C ∈ layer E n) {f : Dual E}
    (hf : f ∈ C) : ∃ D ∈ layer E m, f ∈ D ∧ D ⊆ C := by
  induction m, hle using Nat.le_induction with
  | base => exact ⟨C, hc, hf, Set.Subset.rfl⟩
  | succ m _ ih =>
    obtain ⟨D, hd, he, hd'⟩ := ih
    obtain ⟨A, ha, hf', ha'⟩ := layer_child hd he
    exact ⟨A, ha, hf', ha'.trans hd'⟩

lemma layer_inherit {n m : ℕ} (hle : n ≤ m) {C : Region E} (hc : C ∈ layer E n) :
    ∃ D ∈ layer E m, rep m D = rep n C := by
  induction m, hle using Nat.le_induction with
  | base => exact ⟨C, hc, rfl⟩
  | succ m _ ih =>
    obtain ⟨D, hd, he⟩ := ih
    have ha : ({rep m D} : Region E) ∈ layer E (m+1) := by
      rw [layer]
      exact Set.mem_iUnion₂.mpr ⟨D, hd, Or.inl rfl⟩
    exact ⟨_, ha, (Set.mem_singleton_iff.mp (rep_mem (layer_valid ha) _)).trans he⟩

lemma layer_slab {k n : ℕ} (hk : k < n) {C : Region E} (hc : C ∈ layer E n)
    {f g : Dual E} (hf : f ∈ C) (hg : g ∈ C) :
    |f (denseSeq E k) - g (denseSeq E k)| ≤ 2 := by
  induction n generalizing C with
  | zero => omega
  | succ n ih =>
    rw [layer] at hc
    obtain ⟨D, hd, he⟩ := Set.mem_iUnion₂.mp hc
    have info := child_info (layer_valid hd) he
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hl
    · exact info.2.2 _ hf _ hg
    · exact ih hl hd (info.2.1 hf) (info.2.1 hg)


/-- Shrinking in each weak-star coordinate, uniformly across the level.
A fixed slab width suffices because we can approximate any large multiple. -/
lemma layer_eval (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ C ∈ layer E n, ∀ f ∈ C, ∀ g ∈ C, |f x - g x| ≤ ε := by
  let t := 4 / ε
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt (t • x) zero_lt_one
  rw [dist_eq_norm] at hk
  filter_upwards [eventually_gt_atTop k] with n hn C hc f hf g hg
  have ha := (unit_bound ((layer_valid hc).unit f hf) _).trans hk.le
  have hb := (unit_bound ((layer_valid hc).unit g hg) _).trans hk.le
  rw [map_sub, map_smul, smul_eq_mul] at ha hb
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, mul_sub, abs_of_pos ht, show t * ε = 4 from div_mul_cancel₀ _ hε.ne']
  exact abs_le.mpr (by
    constructor <;> linarith [abs_le.mp ha, abs_le.mp hb, abs_le.mp (layer_slab hn hc hf hg)])

/-- Every fixed closed norm ball missing h eventually misses every cell containing h. -/
lemma avoid_ball (h b : Dual E) {r : ℝ} (hr : 0 ≤ r) (hh : ¬ ‖h - b‖ ≤ r) :
    ∀ᶠ n in atTop, ∀ C ∈ layer E n, h ∈ C → ∀ f ∈ C, ¬ ‖f - b‖ ≤ r := by
  have hw : ¬ ∀ x, ‖(h - b) x‖ ≤ r * ‖x‖ :=
    fun ht => hh ((h - b).opNorm_le_bound hr ht)
  push Not at hw
  obtain ⟨x, hx⟩ := hw
  change r * ‖x‖ < ‖h x - b x‖ at hx
  rw [Real.norm_eq_abs] at hx
  filter_upwards [layer_eval x (half_pos (sub_pos.mpr hx))] with n hn C hc h' f hf hf'
  have ha := (f - b).le_of_opNorm_le hf' x
  change ‖f x - b x‖ ≤ _ at ha
  rw [Real.norm_eq_abs] at ha
  linarith [hn C hc h h' f hf, abs_sub_le (h x) (f x) (b x)]

lemma pass_eventually (h : Dual E) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ C ∈ layer E n, h ∈ C → Pass C k h := by
  have htest : ∀ᶠ n in atTop, ∀ j ∈ Set.Iio k,
      ∀ C ∈ layer E n, h ∈ C → meets C j → h ∈ test E j := by
    rw [eventually_all_finite (Set.finite_Iio k)]
    intro j _
    by_cases ht : h ∈ test E j
    · exact .of_forall fun _ _ _ _ _ => ht
    · let q := denseSeq (Dual E × ℝ) j
      filter_upwards [avoid_ball h q.1 (abs_nonneg q.2) ht] with n hn C hc hh hm
      obtain ⟨f, hf, he⟩ := hm
      exact (hn C hc hh f hf he).elim
  filter_upwards [htest] with n hn C hc hh j hj
  exact hn j hj C hc hh

/-- Norm control for the representative, pointwise in the dual vector h. -/
lemma rep_norm (h : Dual E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ C ∈ layer E n, h ∈ C → ‖rep n C - h‖ ≤ ε := by
  obtain ⟨j, hj, small⟩ := small_test h hε
  filter_upwards [eventually_ge_atTop (j+1), pass_eventually h (j+1)] with n hn he C hc hh
  have hp := ((exists_pick C n).choose_spec ⟨h, hh⟩).2 (j+1) hn ⟨h, hh, he C hc hh⟩
  exact small _ (hp j (Nat.lt_succ_self _) ⟨h, hh, hj⟩)

end Kalton
