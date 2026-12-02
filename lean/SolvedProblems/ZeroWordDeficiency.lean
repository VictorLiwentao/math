module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.PartrecCode
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Tactic

@[expose] public section
namespace FiniteWordDeficiency

open MeasureTheory Filter
open scoped ENNReal Function

abbrev Path := ℕ → Bool

noncomputable def bitLaw : Measure Bool := Measure.uniformOfFinset Finset.univ

instance : IsProbabilityMeasure bitLaw where
  measure_univ := by
    norm_num [bitLaw, Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by finiteness)

noncomputable def fairCoin : Measure Path := Measure.infinitePi (fun _ : ℕ => bitLaw)

def zeros (n : ℕ) : Set Path := {x | ∀ j < n, x j = false}

def shell (n : ℕ) : Set Path :=
  Set.pi (Finset.range (n + 1)) (fun j => {decide (j = n)})

private theorem shell_bits {n : ℕ} {x : Path} (hx : x ∈ shell n) :
    x ∈ zeros n ∧ x n = true := by
  constructor
  · intro j hj
    have he := hx j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))
    simpa [ne_of_lt hj] using he
  · have he := hx n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simpa using he

private theorem measurable_shell (n : ℕ) : MeasurableSet (shell n) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

private theorem disjoint_shell : Pairwise (Disjoint on shell) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact Bool.false_ne_true (((shell_bits hj).1 i h).symm.trans (shell_bits hi).2)
  · exact Bool.false_ne_true (((shell_bits hi).1 j h).symm.trans (shell_bits hj).2)

theorem shell_mass (n : ℕ) : fairCoin (shell n) = (2 : ℝ≥0∞)⁻¹ ^ (n+1) := by
  rw [fairCoin, shell, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [bitLaw, em]

/-- Exponentiated minimum extension deficiency of the all-zero word. -/
noncomputable def best (T : Path → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨅ x : {x // x ∈ zeros n}, T x.val

theorem shell_budget (T : Path → ℝ≥0∞) (hT : ∫⁻ x, T x ∂fairCoin ≤ 1) :
    ∑' n, best T n * (2 : ℝ≥0∞)⁻¹ ^ (n+1) ≤ 1 := by
  calc
    _ ≤ ∑' n, ∫⁻ x in shell n, T x ∂fairCoin := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← shell_mass, ← setLIntegral_const]
      exact setLIntegral_mono' (measurable_shell n) fun x hx =>
        iInf_le (fun x : {x // x ∈ zeros n} => T x.val) ⟨x, (shell_bits hx).1⟩
    _ = ∫⁻ x in ⋃ n, shell n, T x ∂fairCoin :=
      (lintegral_iUnion measurable_shell disjoint_shell T).symm
    _ ≤ ∫⁻ x, T x ∂fairCoin := setLIntegral_le_lintegral _ _
    _ ≤ 1 := hT

/-- A binary word is its length together with its big-endian unsigned value.
The second natural is smaller than two to the power of the first. -/
abbrev Word := ℕ × ℕ

/-- A lower semicomputable nonnegative real has a computable sequence
of rational approximants whose supremum equals it. -/
def LowerEffective (F : Word → ℝ) : Prop :=
  ∃ a b : (Word × ℕ) → ℕ, Computable a ∧ Computable b ∧
    ∀ w, F w = (⨆ t : ℕ, ((a (w,t) : ℝ) / (b (w,t) + 1))) ∧
      BddAbove (Set.range fun t : ℕ => ((a (w,t) : ℝ) / (b (w,t) + 1)))

def TreeSemimeasure (F : Word → ℝ) : Prop :=
  (∀ w, 0 ≤ F w) ∧ F (0,0) ≤ 1 ∧
  ∀ n i, i < 2^n → F (n+1,2*i) + F (n+1,2*i+1) ≤ F (n,i)

def Universal (M : Word → ℝ) : Prop :=
  TreeSemimeasure M ∧ LowerEffective M ∧ ∀ F : Word → ℝ,
    TreeSemimeasure F → LowerEffective F →
      ∃ a : ℝ, 0 < a ∧ ∀ n i, i < 2^n → a * F (n,i) ≤ M (n,i)

private def zeroMass (w : Word) : ℝ := if w.2 = 0 then 1 else 0

private theorem effective_zeroMass : LowerEffective zeroMass := by
  let a : (Word × ℕ) → ℕ := fun p => if p.1.2 = 0 then 1 else 0
  have ha : Computable a := by
    exact (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)).to_comp
  refine ⟨a, fun _ => 0, ha, Computable.const 0, ?_⟩
  intro w
  by_cases h : w.2 = 0 <;> simp [a, zeroMass, h]

private theorem zeroMass_tree : TreeSemimeasure zeroMass := by
  refine ⟨fun w => ?_, by simp [zeroMass], ?_⟩
  · dsimp [zeroMass]; split <;> norm_num
  · intro n i _
    by_cases h : i = 0 <;> simp [zeroMass, h]

theorem zero_path_mass {M : Word → ℝ} (hM : Universal M) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ M (n,0) := by
  obtain ⟨a, ha, h⟩ := hM.2.2 zeroMass zeroMass_tree effective_zeroMass
  exact ⟨a, ha, fun n => by simpa [zeroMass] using h n 0 (by positivity)⟩

/-- Along arbitrarily long zero words the unconditional a priori estimate
overestimates the minimum expectation deficiency by at least log₂ n − O(1).
A universal expectation test has a positive uniform lower bound because it
dominates the constant test. -/
theorem zero_word_logarithmic_gap {M : Word → ℝ} (hM : Universal M)
    (T : Path → ℝ≥0∞) (hT : ∫⁻ x, T x ∂fairCoin ≤ 1)
    (hpos : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ x, ε ≤ T x) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
      Real.logb 2 (n : ℝ) - C ≤
        max 0 ((n : ℝ) + Real.logb 2 (M (n,0))) - Real.logb 2 (best T n).toReal := by
  obtain ⟨a, ha, hMzero⟩ := zero_path_mass hM
  obtain ⟨ε, hε, hfloor⟩ := hpos
  let w (n : ℕ) : ℝ≥0∞ := best T n * (2 : ℝ≥0∞)⁻¹ ^ (n+1)
  have budget : ∑' n, w n ≤ 1 := shell_budget T hT
  have hw (n : ℕ) : w n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum n).trans budget)
  have summ := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top budget)
  refine ⟨1 - Real.logb 2 a, fun N => ?_⟩
  have small : ∃ n ≥ max N 1, (w n).toReal < 1 / (n : ℝ) := by
    by_contra! h
    apply Real.not_summable_one_div_natCast
    apply summ.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))] using h n hn
  obtain ⟨n, hn, hnsmall⟩ := small
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 1) ((le_max_right N 1).trans hn)
  have haM := hMzero n
  have hbest : best T n ≠ ∞ := by
    intro e
    have h := hw n
    simp [w, e] at h
  have hbpos : 0 < (best T n).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hε.trans_le (le_iInf fun x => hfloor x.val))) hbest
  have hsmall' : (best T n).toReal / (2 : ℝ)^(n+1) < 1 / (n : ℝ) := by
    simpa [w, ENNReal.toReal_mul, ENNReal.toReal_pow, div_eq_mul_inv] using hnsmall
  have hb : (best T n).toReal ≤ (2 : ℝ)^(n+1) / (n : ℝ) := by
    have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hsmall'
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hbpos hb
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have haLog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ha haM
  refine ⟨n, (le_max_left N 1).trans hn, hn0, ?_⟩
  push_cast at hlog
  linarith [le_max_right (0 : ℝ) ((n : ℝ) + Real.logb 2 (M (n,0)))]

end FiniteWordDeficiency
