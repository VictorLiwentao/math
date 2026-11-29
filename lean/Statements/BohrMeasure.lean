module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

section

namespace BohrSupport

abbrev Circle := AddCircle (1 : ℝ)

/-- An ideal on the natural numbers containing all finite sets. -/
structure Ideal where
  small : Set ℕ → Prop
  finite_mem : ∀ {s}, s.Finite → small s
  lower : ∀ {s t}, s ⊆ t → small t → small s
  join : ∀ {s t}, small s → small t → small (s ∪ t)
  proper : ¬ small Set.univ

def converges (I : Ideal) (a : ℕ → ℤ) : Prop :=
  ∀ (x : Circle) (ε : ℝ), 0 < ε → I.small {n | ε ≤ ‖a n • x‖}

def supportTest (I : Ideal) : Prop :=
  ∀ a : ℕ → ℤ, converges I a → I.small {n | a n ≠ 0}

/-- A positive-integer set is Bohr-small if it misses a basic
neighborhood given by finitely many circle coordinates and tolerances. -/
def smallBohr (s : Set ℕ+) : Prop :=
  ∃ L : List (Circle × {ε : ℝ // 0 < ε}), ∀ m ∈ s,
    ∃ p ∈ L, p.2.val ≤ ‖(m : ℕ) • p.1‖

/-- Katětov reduction to the ideal restricted to A. A total map can always
be used by assigning the positive integer one outside A. -/
def reduces (I : Ideal) (A : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ+, ∀ s, smallBohr s → I.small (A ∩ f ⁻¹' s)

theorem generators (I : Ideal) (A : Set ℕ) (f : ℕ → ℕ+) :
    (∀ s, smallBohr s → I.small (A ∩ f ⁻¹' s)) ↔
    ∀ (x : Circle) (ε : ℝ), 0 < ε → I.small (A ∩ {n | ε ≤ ‖(f n : ℕ) • x‖}) := by
  constructor
  · intro h x ε pos
    apply h {m | ε ≤ ‖(m : ℕ) • x‖}
    exact ⟨[(x, ⟨ε, pos⟩)], fun m hm => ⟨_, List.mem_cons_self, hm⟩⟩
  · intro h s hs
    obtain ⟨L, covers⟩ := hs
    let U (L : List (Circle × {ε : ℝ // 0 < ε})) : Set ℕ :=
      {n | n ∈ A ∧ ∃ p ∈ L, p.2.val ≤ ‖(f n : ℕ) • p.1‖}
    have small (l) : I.small (U l) := by
      induction l with
      | nil =>
        apply I.lower (t := ∅) _ (I.finite_mem Set.finite_empty)
        rintro n ⟨_,p,hp,_⟩
        cases hp
      | cons p ps ih =>
        apply I.lower _ (I.join (h p.1 _ p.2.property) ih)
        rintro n ⟨an,q,hq,bad⟩
        rcases List.mem_cons.mp hq with rfl | mem
        · exact Or.inl ⟨an,bad⟩
        · exact Or.inr ⟨an,q,mem,bad⟩
    exact I.lower (fun n hn => ⟨hn.1,covers _ hn.2⟩ : A ∩ f ⁻¹' s ⊆ U L) (small L)

theorem criterion (I : Ideal) : supportTest I ↔ ∀ A, ¬ I.small A → ¬ reduces I A := by
  classical
  constructor
  · intro test A large red
    obtain ⟨f,hf⟩ := red
    let a (n : ℕ) : ℤ := if n ∈ A then ((f n : ℕ) : ℤ) else 0
    have cv : converges I a := by
      intro x ε pos
      apply I.lower _ ((generators I A f).1 hf x ε pos)
      intro n hn
      change ε ≤ ‖a n • x‖ at hn
      by_cases mem : n ∈ A
      · exact ⟨mem,by simpa [a, mem] using hn⟩
      · simp [a,mem,not_le.mpr pos] at hn
    apply large
    apply I.lower _ (test a cv)
    intro n hn
    simp [a,hn,(f n).ne_zero]
  · intro no a cv
    by_contra large
    let A := {n | a n ≠ 0}
    let f (n : ℕ) : ℕ+ := if h : a n ≠ 0 then ⟨(a n).natAbs,Int.natAbs_pos.mpr h⟩ else 1
    apply no A large
    refine ⟨f,(generators I A f).2 ?_⟩
    intro x ε pos
    apply I.lower _ (cv x ε pos)
    rintro n ⟨hn,hbad⟩
    change a n ≠ 0 at hn
    simpa [f,hn] using hbad

end BohrSupport

end

section

namespace BohrSupport
open MeasureTheory Set Filter
open scoped Topology

noncomputable section
open Classical

def arc : Set Circle := {x | 1 / 4 < ‖x‖}

theorem arc_open : IsOpen arc := isOpen_lt continuous_const continuous_norm

theorem arc_mass : 0 < (volume : Measure Circle).real arc := by
  refine ENNReal.toReal_pos (arc_open.measure_pos volume ?_).ne' (measure_ne_top _ _)
  refine ⟨((1 / 2 : ℝ) : Circle), ?_⟩
  change 1 / 4 < ‖((1 / 2 : ℝ) : Circle)‖
  rw [AddCircle.norm_half_period_eq]
  norm_num

def marked (z : ℤ) : Set Circle := (fun x : Circle => z • x) ⁻¹' arc

theorem marked_measurable (z : ℤ) : MeasurableSet (marked z) :=
  (arc_open.preimage (continuous_const_smul z)).measurableSet

theorem marked_integral (z : ℤ) (w : ℝ) :
    ∫ x : Circle, (marked z).indicator (fun _ => w) x =
      (if z ≠ 0 then w else 0) * (volume : Measure Circle).real arc := by
  rw [integral_indicator_const w (marked_measurable z),smul_eq_mul]
  by_cases hz : z = 0
  · subst z
    have he : marked 0 = ∅ := by ext x; simp [marked,arc]
    simp [he]
  · rw [if_pos hz, mul_comm, measureReal_def, marked,
      (Measure.measurePreserving_zsmul (volume : Measure Circle) hz).measure_preimage
        arc_open.measurableSet.nullMeasurableSet]
    rfl

/-- Weighted mass of a subset of indices in the jth finite sample. -/
def mass (d : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (s : Set ℕ) (j : ℕ) : ℝ :=
  ∑ n ∈ d j, if n ∈ s then w j n else 0

/-- If the exceptional sets of all circle points vanish in a sequence of
finite subprobabilities, so does the support of the integer sequence. -/
theorem weighted (a : ℕ → ℤ) (d : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (pos : ∀ j n, 0 ≤ w j n) (bound : ∀ j, ∑ n ∈ d j, w j n ≤ 1)
    (cv : ∀ x : Circle, Tendsto (mass d w {n | 1 / 4 < ‖a n • x‖}) atTop (𝓝 0)) :
    Tendsto (mass d w {n | a n ≠ 0}) atTop (𝓝 0) := by
  let F (j : ℕ) (x : Circle) := ∑ n ∈ d j, (marked (a n)).indicator (fun _ => w j n) x
  have integ j n : Integrable ((marked (a n)).indicator (fun _ : Circle => w j n)) :=
    (integrable_const _).indicator (marked_measurable _)
  have lim := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0:ℝ))
    (fun _ => (1 : ℝ)) (fun j => (integrable_finsetSum _ (fun n _ => integ j n)).aestronglyMeasurable)
    (integrable_const _) (fun j => Filter.Eventually.of_forall fun x => by
      have nonneg : 0 ≤ F j x := Finset.sum_nonneg fun n _ =>
        Set.indicator_nonneg (fun _ _ => pos j n) x
      rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
      apply le_trans _ (bound j)
      apply Finset.sum_le_sum
      intro n _
      by_cases hx : x ∈ marked (a n) <;> simp [hx, pos j n])
    (Filter.Eventually.of_forall fun x => by
      apply (cv x).congr
      intro j
      simp only [F,mass,Set.indicator_apply,marked,arc,Set.mem_preimage,Set.mem_ofPred_eq])
  have eval (j : ℕ) : ∫ x, F j x = mass d w {n | a n ≠ 0} j * (volume : Measure Circle).real arc := by
    rw [show (∫ x, F j x) = _ from integral_finsetSum _ (fun n _ => integ j n)]
    simp only [marked_integral,mass,Set.mem_ofPred_eq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : a n = 0 <;> simp [h]
  simp only [eval,integral_zero] at lim
  simpa only [mul_div_cancel_right₀ _ arc_mass.ne',zero_div] using lim.div_const ((volume : Measure Circle).real arc)

/-- General measure test from the manuscript. -/
theorem measure_test (I : Ideal)
    (tests : ∀ A, ¬ I.small A → ∃ (d : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ j n, 0 ≤ w j n) ∧ (∀ j, ∑ n ∈ d j, w j n ≤ 1) ∧
      (∀ s, I.small s → Tendsto (mass d w s) atTop (𝓝 0)) ∧
      ¬ Tendsto (mass d w A) atTop (𝓝 0)) : supportTest I := by
  intro a cv
  by_contra h
  obtain ⟨d,w,pos,bd,small,large⟩ := tests _ h
  apply large (weighted a d w pos bd ?_)
  intro x
  apply small
  apply I.lower _ (cv x (1/4) (by norm_num))
  intro n hn
  change 1 / 4 < ‖a n • x‖ at hn
  exact hn.le

def fraction (s : Set ℕ) (j : ℕ) : ℝ :=
  ((Finset.range (j+1)).filter (· ∈ s)).card / ((j+1 : ℕ) : ℝ)

/-- Statistical convergence of all circle multiples forces the natural
density of the nonzero support to exist and equal zero. -/
theorem density_zero (a : ℕ → ℤ)
    (cv : ∀ (x : Circle) (ε : ℝ), 0 < ε →
      Tendsto (fraction {n | ε < ‖a n • x‖}) atTop (𝓝 0)) :
    Tendsto (fraction {n | a n ≠ 0}) atTop (𝓝 0) := by
  let d (j : ℕ) := Finset.range (j+1)
  let w (j n : ℕ) : ℝ := 1 / ((j+1 : ℕ) : ℝ)
  have eqm (s : Set ℕ) : mass d w s = fraction s := by
    funext j
    simp [mass,d,w,fraction,div_eq_mul_inv,Finset.sum_ite]
  rw [← eqm]
  apply weighted a d w
  · intro j n; dsimp [w]; positivity
  · intro j
    have h : (j : ℝ) + 1 ≠ 0 := by positivity
    simp [d,w,div_eq_mul_inv,h]
  · intro x; rw [eqm]; exact cv x _ (by norm_num)

end
end BohrSupport

end
