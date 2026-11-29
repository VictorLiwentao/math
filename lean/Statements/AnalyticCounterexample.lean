module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity

@[expose] public section

section

namespace FubiniAnalytic
open Set Filter MeasureTheory
open scoped Topology

abbrev Path := ℕ → ℕ
abbrev Node := Σ k : ℕ, Fin k → ℕ
abbrev Idx := ℕ × Node

def node (b : Path) (k : ℕ) : Node := ⟨k,fun i => b i.val⟩
def often (P : ℕ → Prop) := ∀ N, ∃ i ≥ N, P i

theorem often_mono {P Q : ℕ → Prop} (h : often P) (pq : ∀ i, P i → Q i) : often Q := by
  intro N
  obtain ⟨i,hi,hp⟩ := h N
  exact ⟨i,hi,pq i hp⟩

theorem often_or {P Q : ℕ → Prop} (h : often (fun n => P n ∨ Q n)) : often P ∨ often Q := by
  classical
  by_contra! bad
  obtain ⟨a,ha⟩ : ∃ a, ∀ i ≥ a, ¬ P i := by simpa [often] using bad.1
  obtain ⟨b,hb⟩ : ∃ b, ∀ i ≥ b, ¬ Q i := by simpa [often] using bad.2
  obtain ⟨i,hi,pi | qi⟩ := h (max a b)
  · exact ha i ((le_max_left ..).trans hi) pi
  · exact hb i ((le_max_right ..).trans hi) qi

def goodRow (A : Set Idx) (i : ℕ) : Prop := ∃ b : Path, often fun k => (i,node b k) ∈ A

/-- Positive sets for Fin times the ideal of branch-finite sets of nodes. -/
def positive (A : Set Idx) : Prop := often (goodRow A)

theorem pos_mono {A B : Set Idx} (h : positive A) (ab : A ⊆ B) : positive B := by
  refine often_mono h fun i ⟨b,hb⟩ => ⟨b, often_mono hb fun k hk => ab hk⟩

theorem positive_union {A B : Set Idx} : positive (A ∪ B) ↔ positive A ∨ positive B := by
  constructor
  · intro h
    apply often_or
    apply often_mono h
    rintro i ⟨b,hb⟩
    rcases often_or hb with ha | hc
    · exact Or.inl ⟨b,ha⟩
    · exact Or.inr ⟨b,hc⟩
  · intro hab
    exact hab.elim (fun h => pos_mono h subset_union_left) (fun h => pos_mono h subset_union_right)

theorem finite_small {A : Set Idx} (hf : A.Finite) : ¬ positive A := by
  obtain ⟨m,hm⟩ := (hf.image Prod.fst).bddAbove
  intro pos
  obtain ⟨i,hi,b,hb⟩ := pos (m+1)
  obtain ⟨k,_,hk⟩ := hb 0
  exact (Nat.not_succ_le_self m) (hi.trans (hm ⟨_,hk,rfl⟩))

theorem pos_univ : positive univ := fun N => ⟨N,le_rfl,fun _ => 0,fun T => ⟨T,le_rfl,trivial⟩⟩

/-- Genuine ideal limits: a positive restriction has only finitely many
exceptions outside every ball centered at the limit. -/
def limits {X : Type*} [MetricSpace X] (s : Idx → X) : Set X :=
  {x | ∃ A : Set Idx, positive A ∧ ∀ ε : ℝ, 0 < ε → {n ∈ A | ε ≤ dist (s n) x}.Finite}

def rowLimits {X : Type*} [MetricSpace X] (s : Idx → X) (i : ℕ) : Set X :=
  {x | ∃ b : Path, ∀ T : ℕ, ∃ k ≥ T, dist (s (i,node b k)) x < 1/((T:ℝ)+1)}

theorem formula {X : Type*} [MetricSpace X] (s : Idx → X) (x : X) :
    x ∈ limits s ↔ often (fun i => x ∈ rowLimits s i) := by
  classical
  constructor
  · rintro ⟨A,ha,conv⟩
    apply often_mono ha
    rintro i ⟨b,hb⟩
    refine ⟨b,fun T => ?_⟩
    let ε : ℝ := 1 / ((T:ℝ)+1)
    obtain ⟨m,hm⟩ := ((conv ε (by dsimp [ε]; positivity)).image (fun p : Idx => p.2.1)).bddAbove
    obtain ⟨k,hk,mem⟩ := hb (max T (m+1))
    refine ⟨k,(le_max_left ..).trans hk,?_⟩
    by_contra! bad
    have le : k ≤ m := hm ⟨(i,node b k),⟨mem,bad⟩,rfl⟩
    omega
  · intro h
    choose i hi b hb using h
    choose k hk close using hb
    let g (p : ℕ × ℕ) : Idx := (i p.1,node (b p.1) (k p.1 (p.1+p.2)))
    refine ⟨Set.range g,?_,?_⟩
    · intro N
      refine ⟨i N,hi N,b N,fun T => ⟨k N (N+T),?_,⟨(N,T),rfl⟩⟩⟩
      exact (Nat.le_add_left ..).trans (hk N _)
    · intro ε hε
      obtain ⟨T,hT⟩ := exists_nat_one_div_lt hε
      apply (((finite_Iic T).prod (finite_Iic T)).image g).subset
      rintro _ ⟨⟨⟨j,t⟩,rfl⟩,bad⟩
      have lt : j+t < T := by
        by_contra! le
        have hfrac : 1 / ((j+t : ℕ) + 1 : ℝ) ≤ 1 / ((T:ℝ)+1) :=
          one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr le) _)
        exact (close j (j+t)).not_ge ((hfrac.trans hT.le).trans bad)
      exact ⟨(j,t),⟨by change j ≤ T; omega,by change t ≤ T; omega⟩,rfl⟩

/-- Every descending sequence of positives has a positive lower bound
modulo the product ideal. -/
theorem diagonal (A : ℕ → Set Idx) (anti : Antitone A) (h : ∀ n, positive (A n)) :
    ∃ B : Set Idx, positive B ∧ ∀ n, ¬ positive (B \ A n) := by
  choose i hi hr using fun j => h j j
  let B : Set Idx := {p | ∃ j, p.1 = i j ∧ p ∈ A j}
  refine ⟨B,fun N => ⟨i N,hi N,?_⟩,?_⟩
  · obtain ⟨b,hb⟩ := hr N
    exact ⟨b,often_mono hb fun k hk => ⟨N,rfl,hk⟩⟩
  · intro n contra
    obtain ⟨M,hm⟩ := ((finite_Iio n).image i).bddAbove
    obtain ⟨r,hr,b,hb⟩ := contra (M+1)
    obtain ⟨k,_,⟨⟨j,he,mem⟩,neg⟩⟩ := hb 0
    have jn : j < n := by
      by_contra! le
      exact neg (anti le mem)
    have le : i j ≤ M := hm ⟨j,jn,rfl⟩
    change r = i j at he
    omega

/-- Along every branch of every binary ideal scheme its obstruction
condition fails. This rules out the required nonempty set of branches. -/
theorem no_scheme (A : List Bool → Set Idx) (h : ∀ u, positive (A u))
    (down : ∀ u b, A (u ++ [b]) ⊆ A u) (branch : ℕ → Bool) :
    ∃ B, positive B ∧ ∀ n, ¬ positive (B \ A (List.ofFn (fun j : Fin n => branch j))) := by
  apply diagonal _ _ (fun n => h _)
  apply antitone_nat_of_succ_le
  intro n
  rw [List.ofFn_succ_last]
  exact down (List.ofFn (fun j : Fin n => branch j)) (branch n)

theorem often_analytic {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (U : ℕ → Set Z) (h : ∀ i, AnalyticSet (U i)) :
    AnalyticSet {z | often fun i => z ∈ U i} := by
  have eq : {z | often fun i => z ∈ U i} = ⋂ N : ℕ, ⋃ l : ℕ, U (N+l) := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion, often]
    constructor
    · intro hz N
      obtain ⟨i,hi,mem⟩ := hz N
      exact ⟨i-N,by simpa [Nat.add_sub_of_le hi] using mem⟩
    · intro hz N
      obtain ⟨l,mem⟩ := hz N
      exact ⟨_,Nat.le_add_right ..,mem⟩
  rw [eq]
  exact AnalyticSet.iInter fun N => AnalyticSet.iUnion fun l => h _

theorem projected {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (U : ℕ → ℕ → Set (Z × Path)) (h : ∀ N k, AnalyticSet (U N k)) :
    AnalyticSet {z | ∃ b : Path, ∀ N, ∃ k ≥ N, (z,b) ∈ U N k} := by
  let D := ⋂ N : ℕ, ⋃ l : ℕ, U N (N+l)
  have eq : {z | ∃ b : Path, ∀ N, ∃ k ≥ N, (z,b) ∈ U N k} = Prod.fst '' D := by
    ext z
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨(z,b),mem_iInter.mpr fun N => ?_,rfl⟩
      obtain ⟨k,hk,mem⟩ := hb N
      exact mem_iUnion.mpr ⟨k-N,by simpa [Nat.add_sub_of_le hk] using mem⟩
    · rintro ⟨⟨z,b⟩,hb,rfl⟩
      refine ⟨b,fun N => ?_⟩
      obtain ⟨l,mem⟩ := mem_iUnion.mp (mem_iInter.mp hb N)
      exact ⟨_,Nat.le_add_right ..,mem⟩
  rw [eq]
  exact (AnalyticSet.iInter (fun N => AnalyticSet.iUnion fun l => h N (N+l))).image_of_continuous continuous_fst

/-- The product ideal is coanalytic as a subset of the Cantor cube. -/
theorem coanalytic : AnalyticSet {c : Idx → Bool | positive {p | c p = true}} := by
  have : PolishSpace (Idx → Bool) := by constructor
  have : PolishSpace ((Idx → Bool) × Path) := by constructor
  apply often_analytic
  intro i
  apply projected (fun _ k => {p : (Idx → Bool) × Path | p.1 (i,node p.2 k) = true})
  intro N k
  have ev : Continuous (fun p : (Idx → Bool) × (Fin k → ℕ) => p.1 (i,⟨k,p.2⟩)) :=
    continuous_prod_of_discrete_right.mpr fun v => (continuous_apply (A := fun _ : Idx => Bool) (i,⟨k,v⟩))
  have pr : Continuous (fun p : (Idx → Bool) × Path => (p.1, fun j : Fin k => p.2 j)) :=
    continuous_fst.prodMk (continuous_pi fun j => (continuous_apply j.val).comp continuous_snd)
  exact (isClosed_eq (ev.comp pr) continuous_const).analyticSet

theorem analytic_limits {X : Type*} [MetricSpace X] [PolishSpace X] (s : Idx → X) :
    AnalyticSet (limits s) := by
  simp_rw [show limits s = {x | often (fun i => x ∈ rowLimits s i)} from Set.ext (formula s)]
  apply often_analytic
  intro i
  apply projected (fun T k => {p | dist (s (i,node p.2 k)) p.1 < 1/((T:ℝ)+1)})
  intro T k
  have ev : Continuous (fun v : Fin k → ℕ => s (i,⟨k,v⟩)) := continuous_of_discreteTopology
  have pr : Continuous (fun p : X × Path => fun j : Fin k => p.2 j) :=
    continuous_pi fun j => (continuous_apply j.val).comp continuous_snd
  letI : MeasurableSpace (X × Path) := borel _
  haveI : BorelSpace (X × Path) := ⟨rfl⟩
  exact (isOpen_lt ((ev.comp pr).dist continuous_fst) continuous_const).measurableSet.analyticSet

end FubiniAnalytic

end

section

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

end
