module

public import SolvedProblems.FubiniAnalytic

@[expose] public section

namespace FubiniAnalytic
open Set Filter MeasureTheory
open scoped Topology

def pad (u : Node) (n : ℕ) : ℕ := if h : n < u.1 then u.2 ⟨n,h⟩ else 0

theorem pad_converges (b : Path) : Tendsto (fun k => pad (node b k)) atTop (𝓝 b) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  simp [pad,node,show n < k by omega]

/-- Reading a continuous Baire-space parametrization on padded prefixes
realizes precisely its range. -/
theorem realize_range {X : Type*} [MetricSpace X] (F : Path → X) (hF : Continuous F) :
    limits (fun p : Idx => F (pad p.2)) = Set.range F := by
  ext x
  rw [formula]
  constructor
  · intro hx
    obtain ⟨_,_,b,hb⟩ := hx 0
    choose k hk hh using hb
    have kt : Tendsto k atTop atTop := tendsto_atTop.mpr fun n =>
      eventually_atTop.mpr ⟨n,fun m hm => hm.trans (hk m)⟩
    have toF := hF.continuousAt.tendsto.comp ((pad_converges b).comp kt)
    have tox : Tendsto (fun t => F (pad (node b (k t)))) atTop (𝓝 x) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N,fun t ht => (hh t).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr ht) _)).trans hN.le
    exact ⟨b,tendsto_nhds_unique toF tox⟩
  · rintro ⟨b,rfl⟩ N
    refine ⟨N,le_rfl,b,fun T => ?_⟩
    have toF : Tendsto (fun k => F (pad (node b k))) atTop (𝓝 (F b)) :=
      hF.continuousAt.tendsto.comp (pad_converges b)
    obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp toF (1/((T:ℝ)+1)) (by positivity)
    exact ⟨max K T,le_max_right ..,hK _ (le_max_left ..)⟩

/-- The countable product ideal realizes exactly the analytic sets,
using the convention that the empty set is adjoined to the family. -/
theorem realizations {X : Type*} [MetricSpace X] [PolishSpace X] (S : Set X) :
    AnalyticSet S ↔ S = ∅ ∨ ∃ s : Idx → X, limits s = S := by
  constructor
  · intro h
    rw [AnalyticSet] at h
    rcases h with he | ⟨F,hF,rfl⟩
    · exact Or.inl he
    · exact Or.inr ⟨_,realize_range F hF⟩
  · rintro (rfl | ⟨s,rfl⟩)
    · exact analyticSet_empty
    · exact analytic_limits s

/-- The concrete coanalytic ideal simultaneously has the analytic
realization property and excludes even the eventually-zero branch from
the required set of obstruction branches of any ideal scheme. -/
theorem counterexample {X : Type*} [MetricSpace X] [PolishSpace X] :
    AnalyticSet {c : Idx → Bool | positive {p | c p = true}} ∧
    (∀ S : Set X, AnalyticSet S ↔ S = ∅ ∨ ∃ s : Idx → X, limits s = S) ∧
    ∀ A : List Bool → Set Idx, (∀ u, positive (A u)) → (∀ u b, A (u ++ [b]) ⊆ A u) →
      ∃ B, positive B ∧ ∀ n, ¬ positive (B \ A (List.replicate n false)) := by
  refine ⟨coanalytic,realizations,fun A h down => ?_⟩
  simpa only [List.ofFn_const] using no_scheme A h down (fun _ => false)

end FubiniAnalytic
