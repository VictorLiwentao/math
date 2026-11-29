module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace MetricPointOracle
open Set

/-- A positive membership answer is encoded by one. An ERM query asks for the
number of labeling mistakes of the only member of the hypothesis class. -/
inductive Instruction where
  | membership (x : ℝ)
  | empirical (sample : List (ℝ × Bool))
  | output (x : ℝ)

abbrev Rule := List ℝ → List ℕ → Instruction

noncomputable def bit (S : Set ℝ) (x : ℝ) : Bool := by
  classical
  exact decide (x ∈ S)

noncomputable def mistakes (S : Set ℝ) (sample : List (ℝ × Bool)) : ℕ :=
  (sample.filter fun p => bit S p.1 != p.2).length

/-- A finite adaptive run from a given prefix and ordered transcript. -/
inductive Delivers (rule : Rule) (S : Set ℝ) (prefixPoints : List ℝ) :
    List ℕ → ℝ → Prop where
  | output {tr y} (h : rule prefixPoints tr = .output y) : Delivers rule S prefixPoints tr y
  | membership {tr x y} (h : rule prefixPoints tr = .membership x)
      (next : Delivers rule S prefixPoints (tr ++ [(bit S x).toNat]) y) :
      Delivers rule S prefixPoints tr y
  | empirical {tr data y} (h : rule prefixPoints tr = .empirical data)
      (next : Delivers rule S prefixPoints (tr ++ [mistakes S data]) y) :
      Delivers rule S prefixPoints tr y

def value : Instruction → ℝ
  | .output y => y
  | _ => 0

def possible (rule : Rule) (xs : List ℝ) : Set ℝ :=
  Set.range fun tr => value (rule xs tr)

theorem output_in_possible {rule S xs tr y} (h : Delivers rule S xs tr y) :
    y ∈ possible rule xs := by
  induction h with
  | output h => exact ⟨_, congrArg value h⟩
  | membership _ _ ih => exact ih
  | empirical _ _ ih => exact ih

structure Stage where
  points : List ℝ
  reserved : Set ℝ
  thin : reserved.Countable

def blocked (rule : Rule) (s : Stage) := s.reserved ∪ possible rule s.points

theorem fresh_exists (rule : Rule) (s : Stage) (n : ℕ) :
    ∃ x : ℝ, x ∈ Ioo (4*((n:ℝ)+1)) (4*((n:ℝ)+1)+1) ∧ x ∉ blocked rule s := by
  by_contra! h
  have thin := s.thin.union (countable_range (fun tr => value (rule s.points tr)))
  have incl : Ioo (4*((n:ℝ)+1)) (4*((n:ℝ)+1)+1) ⊆ blocked rule s := h
  have := Cardinal.Real.Ioo_countable_iff.mp (thin.mono incl)
  linarith

noncomputable def fresh (rule : Rule) (s : Stage) (n : ℕ) :=
  (fresh_exists rule s n).choose

noncomputable def stage (rule : Rule) : ℕ → Stage
  | 0 => ⟨[], ∅, countable_empty⟩
  | n+1 =>
    let s := stage rule n
    ⟨s.points ++ [fresh rule s n], blocked rule s,
      s.thin.union (countable_range _)⟩

noncomputable def point (rule : Rule) (n : ℕ) := fresh rule (stage rule n) n

theorem stage_points (rule : Rule) (n : ℕ) :
    (stage rule n).points = (List.range n).map (point rule) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (stage rule n).points ++ [point rule n] = _
    rw [ih, List.range_succ, List.map_append]
    rfl

theorem reserved_mono (rule : Rule) : Monotone (fun n => (stage rule n).reserved) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem location (rule : Rule) (n : ℕ) :
    point rule n ∈ Ioo (4*((n:ℝ)+1)) (4*((n:ℝ)+1)+1) :=
  (fresh_exists rule (stage rule n) n).choose_spec.1

theorem separated (rule : Rule) {i j : ℕ} (h : i ≠ j) :
    3 ≤ dist (point rule i) (point rule j) := by
  rcases lt_or_gt_of_ne h with h | h
  · have hi := (location rule i).2
    have hj := (location rule j).1
    have gap : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  · have hi := (location rule i).1
    have hj := (location rule j).2
    have gap : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

theorem closed_range (rule : Rule) : IsClosed (Set.range (point rule)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  let first := ((Finset.range n).image (point rule) : Finset ℝ)
  refine ⟨(first : Set ℝ)ᶜ ∩ Iio n, ?_, first.finite_toSet.isClosed.isOpen_compl.inter isOpen_Iio, ?_⟩
  · rintro y ⟨away, low⟩ ⟨j, rfl⟩
    by_cases h : j < n
    · exact away (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr h, rfl⟩)
    · have hj := (location rule j).1
      have cmp : (n:ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt h)
      change point rule j < n at low
      linarith
  · refine ⟨?_, hn⟩
    rintro hm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
    exact hx ⟨i, he⟩

/-- Each closed unit ball covers at most one of the observations. -/
theorem covering (rule : Rule) (n : ℕ) (centers : Finset ℝ)
    (cover : ∀ i : Fin n, ∃ c ∈ centers, dist (point rule i) c ≤ 1) :
    n ≤ centers.card := by
  classical
  choose c hc hd using cover
  let f (i : Fin n) : ↥centers := ⟨c i, hc i⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have far := separated rule (fun e => ne (Fin.ext e))
    have same : c i = c j := congrArg Subtype.val eq
    have tri := dist_triangle (point rule i) (c i) (point rule j)
    rw [same, dist_comm (c j) (point rule j)] at tri
    have hi := hd i
    rw [same] at hi
    linarith [hd j]
  simpa using Fintype.card_le_of_injective f inj

theorem fails (rule : Rule) (n : ℕ) (y : ℝ)
    (run : Delivers rule (Set.range (point rule)) ((List.range n).map (point rule)) [] y)
    (valid : y ∈ Set.range (point rule)) :
    ∃ i < n, point rule i = y := by
  obtain ⟨j, rfl⟩ := valid
  have hp := output_in_possible run
  rw [←stage_points] at hp
  by_contra! no
  have ge : n ≤ j := le_of_not_gt fun h => no j h rfl
  have now : point rule j ∈ blocked rule (stage rule j) := by
    rcases eq_or_lt_of_le ge with rfl | lt
    · exact Or.inr hp
    · apply Or.inl
      apply reserved_mono rule (Nat.succ_le_of_lt lt)
      exact Or.inr hp
  exact (fresh_exists rule (stage rule j) j).choose_spec.2 now

/-- On one exhaustive stream, every terminating output of this deterministic
black-box strategy is either outside the support or repeats an observation. -/
theorem deterministic_obstruction (rule : Rule) :
    ∃ z : ℕ → ℝ, IsClosed (range z) ∧
      (∀ i : ℕ, z i ∈ Icc (4*((i:ℝ)+1)) (4*((i:ℝ)+1)+1)) ∧
      (∀ i j, i ≠ j → 3 ≤ dist (z i) (z j)) ∧
      (∀ n (C : Finset ℝ), (∀ i : Fin n, ∃ c ∈ C, dist (z i) c ≤ 1) → n ≤ C.card) ∧
      ∀ n y, Delivers rule (range z) ((List.range n).map z) [] y →
        y ∈ range z → ∃ i < n, z i = y :=
  ⟨point rule, closed_range rule, fun i => Ioo_subset_Icc_self (location rule i),
   fun _ _ => separated rule, covering rule, fails rule⟩

end MetricPointOracle
