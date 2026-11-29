module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

@[expose] public section

section

namespace GroupProfiles
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal BoundedContinuousFunction

abbrev Vector := ℕ →ᵇ ℝ
abbrev Sample := {s : Finset ℕ // s.Nonempty}

def indicator (groups : ℕ → Set ℕ) (x i : ℕ) : ℝ := by
  classical
  exact if x ∈ groups i then 1 else 0

theorem indicator_bounds (G : ℕ → Set ℕ) (x i : ℕ) :
    0 ≤ indicator G x i ∧ indicator G x i ≤ 1 := by
  classical
  by_cases h : x ∈ G i <;> simp [indicator,h]

def vector (G : ℕ → Set ℕ) (x : ℕ) : Vector :=
  BoundedContinuousFunction.mkOfBound ⟨indicator G x, continuous_of_discreteTopology⟩ 1
    (fun i j => by
      change |indicator G x i - indicator G x j| ≤ 1
      rw [abs_le]
      have hi := indicator_bounds G x i
      have hj := indicator_bounds G x j
      constructor <;> linarith [hi.1,hi.2,hj.1,hj.2])

theorem vector_norm (G : ℕ → Set ℕ) (x : ℕ) : ‖vector G x‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro i
  change |indicator G x i| ≤ 1
  rw [abs_of_nonneg (indicator_bounds G x i).1]
  exact (indicator_bounds G x i).2

def profile (G : ℕ → Set ℕ) (p : PMF ℕ) : Vector := ∫ x, vector G x ∂p.toMeasure

theorem vector_integrable (G : ℕ → Set ℕ) (p : PMF ℕ) :
    Integrable (vector G) p.toMeasure :=
  ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable,
   HasFiniteIntegral.of_bounded (ae_of_all _ (vector_norm G))⟩

theorem profile_in_closure (G : ℕ → Set ℕ) (p : PMF ℕ) {K : Set ℕ}
    (h : p.support ⊆ K) : profile G p ∈ closure (convexHull ℝ (vector G '' K)) := by
  apply (convex_convexHull ℝ _).closure.integral_mem isClosed_closure _ (vector_integrable G p)
  apply ae_iff_of_countable.mpr
  intro x hx
  rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)] at hx
  exact subset_closure (subset_convexHull ℝ _ ⟨x, h hx, rfl⟩)

theorem weights_normalized {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) : ∑ i, ENNReal.ofReal (w i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), hw, ENNReal.ofReal_one]

def mix {ι : Type} [Fintype ι] (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) (labels : ι → ℕ) : PMF ℕ :=
  (PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (weights_normalized w hn hw)).map labels

theorem profile_mix {ι : Type} [Fintype ι] (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) (labels : ι → ℕ) (G : ℕ → Set ℕ) :
    profile G (mix w hn hw labels) = ∑ i, w i • vector G (labels i) := by
  letI : MeasurableSpace ι := ⊤
  let p := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (weights_normalized w hn hw)
  have hm : Measurable labels := measurable_of_countable _
  change (∫ x, vector G x ∂(p.map labels).toMeasure) = _
  rw [← PMF.toMeasure_map labels p hm, integral_map hm.aemeasurable
    (StronglyMeasurable.of_discrete (f := vector G)).aestronglyMeasurable, p.integral_eq_sum]
  simp [p, ENNReal.toReal_ofReal, hn]

theorem hull_lottery (G : ℕ → Set ℕ) (K : Set ℕ) {v : Vector}
    (hv : v ∈ convexHull ℝ (vector G '' K)) :
    ∃ p : PMF ℕ, p.support.Finite ∧ p.support ⊆ K ∧ profile G p = v := by
  classical
  obtain ⟨ι, inst, w, z, hn, hw, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hv
  choose labels member eq using hz
  refine ⟨mix w hn hw labels, ?_, ?_, ?_⟩
  · rw [mix, PMF.support_map]
    exact (Set.finite_range labels).subset (Set.image_subset_range _ _)
  · intro x hx
    rw [mix, PMF.support_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact member i
  · rw [profile_mix, ← he]
    simp only [eq]

theorem empirical_normalized (s : Sample) : ∑ _i : ↥s.val, ((s.val.card : ℝ)⁻¹) = 1 := by
  have hn : (s.val.card : ℝ) ≠ 0 := by exact_mod_cast s.property.card_ne_zero
  simp [hn]

def empirical (s : Sample) : PMF ℕ :=
  mix (fun _ : ↥s.val => (s.val.card : ℝ)⁻¹) (fun _ => by positivity)
    (empirical_normalized s) Subtype.val

end
end GroupProfiles

end

section

namespace GroupProfiles
noncomputable section
open Set MeasureTheory
open scoped ENNReal

abbrev Family := Set (Set ℕ)
abbrev Generator := Sample → PMF ℕ

def survives (H : Set ℕ) (s : Sample) := (s.val : Set ℕ) ⊆ H

def realizable (V : Family) (s : Sample) := ∃ H ∈ V, survives H s

def common (V : Family) (s : Sample) :=
  {x : ℕ | x ∉ s.val ∧ ∀ H ∈ V, survives H s → x ∈ H}

def error (G : ℕ → Set ℕ) (s : Sample) (p : PMF ℕ) : ℝ :=
  dist (profile G (empirical s)) (profile G p)

def accurate (G : ℕ → Set ℕ) (a : ℝ) (L : Generator) :=
  ∀ s, error G s (L s) < a

def valid (L : Generator) (H : Set ℕ) (n : ℕ) := ∀ s : Sample,
  n ≤ s.val.card → survives H s → (L s).support ⊆ H \ (s.val : Set ℕ)

def uniform (G : ℕ → Set ℕ) (V : Family) :=
  ∀ a : ℝ, 0 < a → ∃ (L : Generator) (n : ℕ), accurate G a L ∧ ∀ H ∈ V, valid L H n

def nonuniform (G : ℕ → Set ℕ) (V : Family) :=
  ∀ a : ℝ, 0 < a → ∃ L : Generator, accurate G a L ∧ ∀ H ∈ V, ∃ n, valid L H n

def defect (G : ℕ → Set ℕ) (V : Family) (s : Sample) : ℝ≥0∞ :=
  Metric.infEDist (profile G (empirical s)) (closure (convexHull ℝ (vector G '' common V s)))

def worst (G : ℕ → Set ℕ) (V : Family) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (s : Sample) (_ : n ≤ s.val.card) (_ : realizable V s), defect G V s

theorem worst_le {G V n a} :
    worst G V n ≤ a ↔ ∀ s : Sample, n ≤ s.val.card → realizable V s → defect G V s ≤ a := by
  simp only [worst,iSup_le_iff]

theorem common_of_valid {L : Generator} {V : Family} {j : ℕ}
    (hv : ∀ H ∈ V, valid L H j) {s : Sample} (hj : j ≤ s.val.card)
    (hs : realizable V s) : (L s).support ⊆ common V s := by
  obtain ⟨H, hH, hr⟩ := hs
  intro x hx
  exact ⟨(hv H hH s hj hr hx).2, fun T hT ht => (hv T hT s hj ht hx).1⟩

theorem defect_le_error {G V s p} (h : p.support ⊆ common V s) :
    defect G V s ≤ ENNReal.ofReal (error G s p) := by
  rw [error, ← edist_dist]
  exact Metric.infEDist_le_edist_of_mem (profile_in_closure G p h)

theorem approximate {G V s a} (h : defect G V s < ENNReal.ofReal a) :
    ∃ p : PMF ℕ, p.support ⊆ common V s ∧ error G s p < a := by
  rw [defect, Metric.infEDist_closure, Metric.infEDist_lt_iff] at h
  obtain ⟨v, hv, near⟩ := h
  obtain ⟨p, _, safe, eq⟩ := hull_lottery _ _ hv
  exact ⟨p, safe, by simpa [error,eq] using edist_lt_ofReal.mp near⟩

def small (G : ℕ → Set ℕ) (V : Family) :=
  ∀ a : ℝ, 0 < a → ∃ n, worst G V n ≤ ENNReal.ofReal a

theorem shrink {a : ℝ} (ha : 0 < a) : ENNReal.ofReal (a/2) < ENNReal.ofReal a :=
  (ENNReal.ofReal_lt_ofReal_iff ha).mpr (half_lt_self ha)

/-- D(V,n) goes to zero precisely when there is one consistency threshold at
each positive representation tolerance. -/
theorem uniform_iff (G : ℕ → Set ℕ) (V : Family) : uniform G V ↔ small G V := by
  classical
  constructor
  · intro uni a ha
    obtain ⟨L,n,acc,safe⟩ := uni a ha
    refine ⟨n,worst_le.mpr fun s h hs => (defect_le_error (common_of_valid safe h hs)).trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (acc s).le
  · intro test a ha
    obtain ⟨n,bound⟩ := test (a/2) (half_pos ha)
    let good (s : Sample) := n ≤ s.val.card ∧ realizable V s
    have obtainLaw (s : Sample) (h : good s) :
        ∃ p : PMF ℕ, p.support ⊆ common V s ∧ error G s p < a :=
      approximate ((worst_le.mp bound s h.1 h.2).trans_lt (shrink ha))
    let L (s : Sample) := if h : good s then (obtainLaw s h).choose else empirical s
    refine ⟨L,n,?_,?_⟩
    · intro s
      by_cases h : good s
      · simpa [L,h] using (obtainLaw s h).choose_spec.2
      · simpa [L,h,error] using ha
    · intro H hH s hn hs x hx
      have h : good s := ⟨hn,H,hH,hs⟩
      simp only [L,dite_eq_left h] at hx
      have ok := (obtainLaw s h).choose_spec.1 hx
      exact ⟨ok.2 H hH hs,ok.1⟩

theorem worst_antitone (G : ℕ → Set ℕ) (V : Family) : Antitone (worst G V) := by
  intro i j hij
  apply worst_le.mpr
  intro s h hs
  exact worst_le.mp (le_refl (worst G V i)) s (hij.trans h) hs

/-- The uniform geometric criterion in its limit form, with an infinite
defect when the fresh intersection is empty. -/
theorem uniform_limit (G : ℕ → Set ℕ) (V : Family) :
    uniform G V ↔ Filter.Tendsto (worst G V) Filter.atTop (nhds 0) := by
  rw [uniform_iff, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    by_cases top : ε = ⊤
    · simp [top]
    obtain ⟨n, hn⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' top)
    rw [ENNReal.ofReal_toReal top] at hn
    exact Filter.eventually_atTop.mpr ⟨n,fun j hj => (worst_antitone G V hj).trans hn⟩
  · intro h a ha
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (h (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha))
    exact ⟨n,hn n le_rfl⟩

def tierTest (G : ℕ → Set ℕ) (V : Family) :=
  ∀ a : ℝ, 0 < a → ∃ tiers : ℕ → Family,
    Monotone tiers ∧ (⋃ n, tiers n) = V ∧ ∀ j, worst G (tiers j) j ≤ ENNReal.ofReal a

theorem nonuniform_iff (G : ℕ → Set ℕ) (V : Family) : nonuniform G V ↔ tierTest G V := by
  classical
  constructor
  · intro nu a ha
    obtain ⟨L, acc, thresholds⟩ := nu a ha
    let tiers (j : ℕ) := {H ∈ V | valid L H j}
    refine ⟨tiers, ?_, ?_, ?_⟩
    · intro i j hij H h
      exact ⟨h.1, fun s hj hs => h.2 s (hij.trans hj) hs⟩
    · ext H
      constructor
      · intro h
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact hj.1
      · intro h
        obtain ⟨j,hj⟩ := thresholds H h
        exact mem_iUnion.mpr ⟨j,h,hj⟩
    · intro j
      apply worst_le.mpr
      intro s hj hr
      have ok := common_of_valid (L := L) (V := tiers j) (fun H hH => hH.2) hj hr
      exact (defect_le_error ok).trans (ENNReal.ofReal_le_ofReal (acc s).le)
  · intro test a ha
    obtain ⟨tiers, mono, cover, bounds⟩ := test (a/2) (half_pos ha)
    let ok (s : Sample) (j : ℕ) := realizable (tiers j) s
    let idx (s : Sample) := Nat.findGreatest (ok s) s.val.card
    let eligible (s : Sample) := ∃ j ≤ s.val.card, ok s j
    have obtainLaw (s : Sample) (h : eligible s) :
        ∃ p : PMF ℕ, p.support ⊆ common (tiers (idx s)) s ∧ error G s p < a := by
      obtain ⟨j,hle,hr⟩ := h
      apply approximate
      exact (worst_le.mp (bounds _) s (Nat.findGreatest_le _) (Nat.findGreatest_spec hle hr)).trans_lt
        (shrink ha)
    let L (s : Sample) := if h : eligible s then (obtainLaw s h).choose else empirical s
    refine ⟨L,?_,?_⟩
    · intro s
      by_cases h : eligible s
      · simpa [L,h] using (obtainLaw s h).choose_spec.2
      · simpa [L,h,error] using ha
    · intro H hH
      rw [←cover] at hH
      obtain ⟨j,hj⟩ := mem_iUnion.mp hH
      refine ⟨j,?_⟩
      intro s hn hs x hx
      have hr : ok s j := ⟨H,hj,hs⟩
      have h : eligible s := ⟨j,hn,hr⟩
      simp only [L,dite_eq_left h] at hx
      have good := (obtainLaw s h).choose_spec.1 hx
      exact ⟨good.2 H (mono (Nat.le_findGreatest hn hr) hj) hs,good.1⟩

end
end GroupProfiles

end
