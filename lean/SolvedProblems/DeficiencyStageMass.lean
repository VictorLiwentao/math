module

public import SolvedProblems.DeficiencyWordMass

@[expose] public section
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
