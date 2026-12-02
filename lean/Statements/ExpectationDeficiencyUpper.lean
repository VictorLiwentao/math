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

namespace FiniteWordDeficiency

open MeasureTheory Filter
open scoped ENNReal Function

def prefixValue (X : Path) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*prefixValue X n + (X n).toNat

def cylinder (w : Word) : Set Path := {X | prefixValue X w.1 = w.2}

theorem prefixValue_lt (X : Path) (n : ℕ) : prefixValue X n < 2^n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [prefixValue, pow_succ]
    cases X n <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem prefixValue_eq (X Y : Path) (n : ℕ) :
    prefixValue X n = prefixValue Y n ↔ ∀ j<n, X j = Y j := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    have eq : prefixValue X (n+1) = prefixValue Y (n+1) ↔
        prefixValue X n = prefixValue Y n ∧ X n = Y n := by
      rw [prefixValue, prefixValue]
      cases X n <;> cases Y n <;> simp <;> omega
    rw [eq, ih]
    constructor
    · rintro ⟨h,e⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
      · exact h _ lt
      · exact e
    · intro h
      exact ⟨fun j hj => h _ (Nat.lt_succ_of_lt hj), h _ (Nat.lt_succ_self _)⟩

theorem exists_extension (n i : ℕ) (hi : i<2^n) : ∃ X : Path, prefixValue X n = i := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by simpa using hi
    exact ⟨fun _ => false, this.symm⟩
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨X,hX⟩ := ih (i/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hi)
    let Y : Path := fun j => if j=n then decide (i%2=1) else X j
    have e : prefixValue Y n = prefixValue X n :=
      (prefixValue_eq ..).mpr fun j hj => by simp [Y,ne_of_lt hj]
    refine ⟨Y,?_⟩
    rw [prefixValue,e,hX]
    change 2*(i/2) + (if n=n then decide (i%2=1) else X n).toNat = i
    rw [if_pos rfl]
    by_cases h : i%2=1 <;> simp [h] <;> omega

private theorem cylinder_as_pi {n i : ℕ} {X : Path} (hX : prefixValue X n = i) :
    cylinder (n,i) = Set.pi (Finset.range n) (fun j => {X j}) := by
  ext Y
  change prefixValue Y n = i ↔ ∀ j ∈ (↑(Finset.range n) : Set ℕ), Y j ∈ {X j}
  simp [← hX, prefixValue_eq]

theorem cylinder_empty {n i : ℕ} (h : ¬i < 2^n) : cylinder (n,i) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro X hx
  exact h ((show prefixValue X n = i from hx) ▸ prefixValue_lt X n)

theorem measurable_cylinder (w : Word) : MeasurableSet (cylinder w) := by
  obtain ⟨n,i⟩ := w
  by_cases hi : i<2^n
  · obtain ⟨X,hX⟩ := exists_extension n i hi
    rw [cylinder_as_pi hX]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  · rw [cylinder_empty hi]; exact .empty

theorem cylinder_probability {n i : ℕ} (hi : i<2^n) :
    fairCoin (cylinder (n,i)) = (2:ℝ≥0∞)⁻¹^n := by
  obtain ⟨X,hX⟩ := exists_extension n i hi
  rw [cylinder_as_pi hX,fairCoin,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [bitLaw]

theorem prefix_quotient (X : Path) (n t : ℕ) :
    prefixValue X (n+t) / 2^t = prefixValue X n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+t.succ = (n+t)+1 by omega, prefixValue, pow_succ, Nat.mul_comm (2^t),
      ← Nat.div_div_eq_div_mul]
    have e : (2*prefixValue X (n+t) + (X (n+t)).toNat)/2 = prefixValue X (n+t) := by
      cases X (n+t) <;> simp <;> omega
    rwa [e]

theorem cylinder_partition (n i t : ℕ) :
    cylinder (n,i) = ⋃ j : Fin (2^t), cylinder (n+t, i*2^t+j.val) := by
  ext X
  constructor
  · intro hx
    let z := prefixValue X (n+t)
    let j : Fin (2^t) := ⟨z%2^t,Nat.mod_lt _ (by positivity)⟩
    refine Set.mem_iUnion.mpr ⟨j,?_⟩
    have h : z/2^t = i := (prefix_quotient X n t).trans hx
    change z = i*2^t + z%2^t
    rw [← h]
    simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div z (2^t)).symm
  · intro hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    change prefixValue X (n+t) = i*2^t+j.val at hj
    change prefixValue X n = i
    rw [← prefix_quotient X n t,hj, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt j.isLt, zero_add]

theorem disjoint_children (n i t : ℕ) :
    Pairwise (Disjoint on fun j : Fin (2^t) => cylinder (n+t,i*2^t+j.val)) := by
  intro a b ne
  apply Set.disjoint_left.mpr
  intro X ha hb
  exact ne (Fin.ext (Nat.add_left_cancel ((show prefixValue X (n+t) = _ from ha).symm.trans hb)))

noncomputable def extensionMin (T : Path → ℝ≥0∞) (w : Word) : ℝ≥0∞ :=
  ⨅ X : {X // X ∈ cylinder w}, T X.val

end FiniteWordDeficiency

namespace FiniteWordDeficiency

open MeasureTheory Filter
open scoped ENNReal

/-- A computable sequence of nonnegative rational cylinder-simple functions.
At stage s only the first s bits are inspected. A common denominator across
the finite partition is allowed to depend on s. -/
structure Approximation where
  num : ℕ × ℕ → ℕ
  den : ℕ → ℕ
  num_computable : Computable num
  den_computable : Computable den

noncomputable def Approximation.atStage (A : Approximation) (s : ℕ) (X : Path) : ℝ≥0∞ :=
  (A.num (s,prefixValue X s) : ℝ≥0∞) / (A.den s+1)

def Represents (A : Approximation) (T : Path → ℝ≥0∞) : Prop :=
  Monotone A.atStage ∧ ∀ X, T X = ⨆ s, A.atStage s X

theorem measurable_prefixValue (n : ℕ) : Measurable (fun X : Path => prefixValue X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_const.mul ih).add ((measurable_of_countable Bool.toNat).comp (measurable_pi_apply n))

theorem Approximation.measurable (A : Approximation) (s : ℕ) : Measurable (A.atStage s) :=
  (measurable_of_countable (fun i : ℕ => (A.num (s,i):ℝ≥0∞)/(A.den s+1))).comp
    (measurable_prefixValue s)

private theorem twoPow_computable : Computable fun n : ℕ => 2^n := by
  have p := Primrec.nat_rec₁ (1 : ℕ) (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂
  apply p.to_comp.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (· * 2) ih

theorem stage_sumC {A : Type} [Primcodable A] {f : A → ℕ → ℕ} {g : A → ℕ}
    (hf : Computable₂ f) (hg : Computable g) :
    Computable (fun a => ∑ j ∈ Finset.range (g a), f a j) := by
  let prev := @Computable.snd ℕ ℕ _ _ |>.comp (@Computable.snd A (ℕ×ℕ) _ _)
  let j := @Computable.fst ℕ ℕ _ _ |>.comp (@Computable.snd A (ℕ×ℕ) _ _)
  have step := Primrec.nat_add.to_comp.to₂.comp prev (hf.comp Computable.fst j)
  apply (Computable.nat_rec hg (Computable.const 0) step.to₂).of_eq
  intro a
  generalize g a = m
  induction m with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih]

def Approximation.numerator (A : Approximation) (w : Word) (t : ℕ) : ℕ :=
  if w.2 < 2^w.1 then ∑ j ∈ Finset.range (2^t), A.num (w.1+t,w.2*2^t+j) else 0

def Approximation.denominator (A : Approximation) (w : Word) (t : ℕ) : ℕ :=
  (A.den (w.1+t)+1)*2^(w.1+t)

theorem Approximation.numerator_computable (A : Approximation) :
    Computable (Function.uncurry A.numerator) := by
  let n := @Computable.fst ℕ ℕ _ _ |>.comp (@Computable.fst Word ℕ _ _)
  let i := @Computable.snd ℕ ℕ _ _ |>.comp (@Computable.fst Word ℕ _ _)
  let t := @Computable.snd Word ℕ _ _
  let st := Primrec.nat_add.to_comp.to₂.comp n t
  let scale := twoPow_computable.comp t
  let pos := Primrec.nat_mul.to_comp.to₂.comp i scale
  let term := A.num_computable.comp ((st.comp Computable.fst).pair
    (Primrec.nat_add.to_comp.to₂.comp (pos.comp Computable.fst) Computable.snd))
  apply (Computable.cond (Primrec.nat_lt.decide.to_comp.to₂.comp i (twoPow_computable.comp n))
    (stage_sumC term.to₂ scale) (Computable.const 0)).of_eq
  intro a
  simp [Approximation.numerator, Function.uncurry]

theorem Approximation.denominator_computable (A : Approximation) :
    Computable (Function.uncurry A.denominator) := by
  let n := @Computable.fst ℕ ℕ _ _ |>.comp (@Computable.fst Word ℕ _ _)
  let st := Primrec.nat_add.to_comp.to₂.comp n (@Computable.snd Word ℕ _ _)
  exact Primrec.nat_mul.to_comp.to₂.comp (Computable.succ.comp (A.den_computable.comp st)) (twoPow_computable.comp st)

private theorem stage_integral (A : Approximation) (n i t : ℕ) :
    (∫⁻ X in cylinder (n,i), A.atStage (n+t) X ∂fairCoin) =
      (A.numerator (n,i) t : ℝ≥0∞) / A.denominator (n,i) t := by
  classical
  by_cases valid : i < 2^n
  · rw [cylinder_partition n i t, lintegral_iUnion (fun _ => measurable_cylinder _) (disjoint_children n i t)]
    have cell (j : Fin (2^t)) :
        (∫⁻ X in cylinder (n+t,i*2^t+j.val), A.atStage (n+t) X ∂fairCoin) =
          (A.num (n+t,i*2^t+j.val):ℝ≥0∞) / (A.den (n+t)+1) * (2:ℝ≥0∞)⁻¹^(n+t) := by
      have hj : i*2^t+j.val < 2^(n+t) := by
        rw [pow_add]
        calc
          _ < (i+1)*2^t := by rw [Nat.succ_mul]; omega
          _ ≤ _ := Nat.mul_le_mul_right _ valid
      calc
        _ = ∫⁻ _X in cylinder (n+t,i*2^t+j.val),
            (A.num (n+t,i*2^t+j.val):ℝ≥0∞) / (A.den (n+t)+1) ∂fairCoin := by
          apply setLIntegral_congr_fun (measurable_cylinder _)
          intro X hx
          simp [Approximation.atStage, show prefixValue X (n+t) = _ from hx]
        _ = _ := by rw [setLIntegral_const, cylinder_probability hj]
    simp_rw [cell]
    rw [tsum_fintype, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (A.num (n+t,i*2^t+j):ℝ≥0∞)/(A.den (n+t)+1))]
    simp [Approximation.numerator, Approximation.denominator, valid, Nat.cast_sum, Nat.cast_mul,
      div_eq_mul_inv, Finset.sum_mul, mul_assoc, ENNReal.mul_inv, ENNReal.inv_pow]
  · simp [cylinder_empty valid, Approximation.numerator,valid]

noncomputable def cylinderMass (T : Path → ℝ≥0∞) (w : Word) : ℝ :=
  (∫⁻ X in cylinder w, T X ∂fairCoin).toReal

theorem cylinderMass_formula {T : Path → ℝ≥0∞} (A : Approximation) (hA : Represents A T)
    (hT : ∫⁻ X, T X ∂fairCoin ≤ 1) : ∀ w : Word,
      cylinderMass T w = (⨆ t, (A.numerator w t : ℝ) / ((A.denominator w t - 1 : ℕ)+1)) ∧
      BddAbove (Set.range fun t => (A.numerator w t : ℝ) / ((A.denominator w t - 1 : ℕ)+1)) := by
  let b : Word × ℕ → ℕ := fun p => A.denominator p.1 p.2 - 1
  intro w
  obtain ⟨n,i⟩ := w
  let u (t : ℕ) := ∫⁻ X in cylinder (n,i), A.atStage (n+t) X ∂fairCoin
  have dom (t : ℕ) : u t ≤ 1 :=
    (setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun X => (hA.2 X) ▸ le_iSup (fun s => A.atStage s X) (n+t)).trans hT)
  have den (t : ℕ) : b ((n,i),t) + 1 = A.denominator (n,i) t := by
    dsimp [b,Approximation.denominator]
    have : 0 < (A.den (n+t)+1)*2^(n+t) := by positivity
    omega
  have vals (t : ℕ) : (u t).toReal =
      ((A.numerator (n,i) t : ℝ) / (b ((n,i),t)+1)) := by
    rw [show u t = _ from stage_integral A n i t]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [← Nat.cast_one, ← Nat.cast_add, den]
  have sequence (X : Path) : T X = ⨆ t, A.atStage (n+t) X := by
    rw [hA.2]
    exact le_antisymm (iSup_le fun s => (hA.1 (Nat.le_add_left s n) X).trans (le_iSup (fun t => A.atStage (n+t) X) s))
      (iSup_le fun s => le_iSup (fun q => A.atStage q X) (n+s))
  constructor
  · unfold cylinderMass
    simp_rw [sequence]
    rw [lintegral_iSup (fun t => A.measurable (n+t)) (fun a b hab => hA.1 (Nat.add_le_add_left hab n))]
    change (⨆ t, u t).toReal = _
    rw [ENNReal.toReal_iSup (fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (dom t))]
    exact iSup_congr vals
  · refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    change (A.numerator (n,i) t : ℝ)/(b ((n,i),t)+1) ≤ 1
    rw [← vals]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (dom t)

theorem cylinderMass_effective {T : Path → ℝ≥0∞} (A : Approximation) (hA : Represents A T)
    (hT : ∫⁻ X, T X ∂fairCoin ≤ 1) : LowerEffective (cylinderMass T) := by
  exact ⟨Function.uncurry A.numerator,fun p => A.denominator p.1 p.2 - 1,A.numerator_computable,
    Primrec.nat_sub.to_comp.to₂.comp A.denominator_computable (Computable.const 1),cylinderMass_formula A hA hT⟩

end FiniteWordDeficiency

namespace FiniteWordDeficiency

open MeasureTheory Filter
open scoped ENNReal

theorem cylinderMass_tree {T : Path → ℝ≥0∞} (hT : ∫⁻ X, T X ∂fairCoin ≤ 1) :
    TreeSemimeasure (cylinderMass T) := by
  have bound (w : Word) : (∫⁻ X in cylinder w, T X ∂fairCoin) ≤ 1 :=
    (setLIntegral_le_lintegral _ _).trans hT
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa [cylinderMass] using ENNReal.toReal_mono ENNReal.one_ne_top (bound (0,0))
  · intro n i _
    have eq : (∫⁻ X in cylinder (n,i), T X ∂fairCoin) =
        (∫⁻ X in cylinder (n+1,2*i), T X ∂fairCoin) +
          ∫⁻ X in cylinder (n+1,2*i+1), T X ∂fairCoin := by
      rw [cylinder_partition n i 1, lintegral_iUnion (fun _ => measurable_cylinder _) (disjoint_children n i 1),
        tsum_fintype]
      simpa [Nat.mul_comm] using Fin.sum_univ_two (fun j : Fin 2 =>
        ∫⁻ X in cylinder (n+1,i*2+j.val), T X ∂fairCoin)
    unfold cylinderMass
    rw [eq, ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (bound _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (bound _))]

/-- For every finite word the best expectation-test extension is bounded
above via the universal semimeasure divided by the cylinder probability,
in the logarithmic deficiency convention of the manuscript. -/
theorem expectation_upper {M : Word → ℝ} (hM : Universal M) {T : Path → ℝ≥0∞}
    (A : Approximation) (hA : Represents A T) (hT : ∫⁻ X, T X ∂fairCoin ≤ 1)
    (hpos : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ X, ε ≤ T X) :
    ∃ C : ℝ, ∀ n i : ℕ, i < 2^n →
      Real.logb 2 (extensionMin T (n,i)).toReal ≤
        max 0 ((n : ℝ) + Real.logb 2 (M (n,i))) + C := by
  obtain ⟨a,ha,dom⟩ := hM.2.2 (cylinderMass T) (cylinderMass_tree hT) (cylinderMass_effective A hA hT)
  obtain ⟨ε,hε,floor⟩ := hpos
  refine ⟨-Real.logb 2 a, fun n i hi => ?_⟩
  let w := (n,i)
  have hbound : (∫⁻ X in cylinder w, T X ∂fairCoin) ≤ 1 := (setLIntegral_le_lintegral _ _).trans hT
  have hm : extensionMin T w * (2:ℝ≥0∞)⁻¹^n ≤ ∫⁻ X in cylinder w, T X ∂fairCoin := by
    rw [← cylinder_probability hi, ← setLIntegral_const]
    exact setLIntegral_mono' (measurable_cylinder w) fun X hx =>
      iInf_le (fun X : {X // X ∈ cylinder w} => T X.val) ⟨X,hx⟩
  have hf : extensionMin T w ≠ ∞ := by
    intro eq
    have b := hm.trans hbound
    simp [eq] at b
  have ep : 0 < (extensionMin T w).toReal := ENNReal.toReal_pos
    (ne_of_gt (hε.trans_le (le_iInf fun X => floor X.val))) hf
  have hav : (extensionMin T w).toReal / (2:ℝ)^n ≤ cylinderMass T w := by
    simpa [div_eq_mul_inv, cylinderMass] using
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hbound) hm
  have leM := dom n i hi
  have massPos : 0 < cylinderMass T w := lt_of_lt_of_le (by positivity) hav
  have mpos : 0<M (n,i) := lt_of_lt_of_le (mul_pos ha massPos) leM
  have hb : (extensionMin T w).toReal ≤ ((2:ℝ)^n * M (n,i))/a := by
    apply (le_div_iff₀ ha).mpr
    have mult := (div_le_iff₀ (by positivity)).mp hav
    calc
      _ ≤ (cylinderMass T w * (2:ℝ)^n)*a := mul_le_mul_of_nonneg_right mult ha.le
      _ = (2:ℝ)^n*(a*cylinderMass T w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left leM (by positivity)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ep hb
  rw [Real.logb_div (by positivity) ha.ne', Real.logb_mul (by positivity) mpos.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  change _ ≤ max 0 ((n:ℝ)+Real.logb 2 (M (n,i))) + -Real.logb 2 a
  linarith [le_max_right 0 ((n:ℝ)+Real.logb 2 (M (n,i)))]

end FiniteWordDeficiency
