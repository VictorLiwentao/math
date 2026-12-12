module
public import SolvedProblems.WitsenhausenSturm

/-! Use two signs to count interior negative critical values. The larger
interval for the queries avoids all endpoint restrictions on the input. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial

def sample (p : Uni) (f : ℕ → ℚ) :=
  f (((List.range ((headInfo p).1+1)).find? (fun i => decide (plug (f i) p ≠ 0))).getD 0)

theorem sample_ne {p : Uni} (hp : poly p ≠ 0) (f : ℕ → ℚ) (hf : Function.Injective f) :
    (poly p).eval (sample p f : ℝ) ≠ 0 := by
  unfold sample
  cases h : (List.range ((headInfo p).1+1)).find? (fun i => decide (plug (f i) p ≠ 0)) with
  | some i =>
    have hi : plug (f i) p ≠ 0 := by simpa using List.find?_some h
    rw [Option.getD_some,←eval_cast]
    exact_mod_cast hi
  | none =>
    exfalso
    let g : Fin ((headInfo p).1+1) → ℝ := fun i => f i
    have hg : Function.Injective g := by
      intro i j he
      exact Fin.ext (hf (Rat.cast_injective he))
    apply hp
    apply (poly p).eq_zero_of_natDegree_lt_card_of_eval_eq_zero hg
    · intro i
      have hi := List.find?_eq_none.mp h i (List.mem_range.mpr i.isLt)
      simp only [decide_eq_true_eq,not_not] at hi
      unfold g
      rw [←eval_cast,hi,Rat.cast_zero]
    simp [(info p).1]

def gate (l r : ℚ) : Uni := times (minus variableX (lit l)) (minus (lit r) variableX)

theorem gate_pos {l r : ℚ} {t : ℝ} (hlr : l ≤ r) :
    0 < (poly (gate l r)).eval t ↔ (l:ℝ) < t ∧ t < (r:ℝ) := by
  have h : (l:ℝ) ≤ r := by exact_mod_cast hlr
  simp only [gate,poly_times,poly_minus,poly_var,poly_lit,eval_mul,eval_sub,eval_X,eval_C]
  rw [mul_pos_iff]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩) <;> constructor <;> linarith
  exact fun h => Or.inl ⟨sub_pos.mpr h.1,sub_pos.mpr h.2⟩

noncomputable def signs (x y : ℝ) : ℤ :=
  (SignType.sign (x^2*y^2):ℤ) + (SignType.sign (x^2*y):ℤ) -
    (SignType.sign (x*y^2):ℤ) - (SignType.sign (x*y):ℤ)

theorem signs_eq (x y : ℝ) : signs x y = if x < 0 ∧ 0 < y then 4 else 0 := by
  simp only [signs,sq,sign_mul]
  rcases lt_trichotomy x 0 with hx|hx|hx <;> rcases lt_trichotomy y 0 with hy|hy|hy <;>
    simp [*,sign_neg,sign_pos] <;> intros <;> linarith

def negativeSum (p f g : Uni) (a b : ℚ) : ℤ :=
  query p (times (power f 2) (power g 2)) a b +
    query p (times (power f 2) g) a b -
    query p (times f (power g 2)) a b - query p (times f g) a b

theorem negativeSum_eq (p f g : Uni) {a b : ℚ} (hab : a < b)
    (ha : (poly p).eval (a:ℝ) ≠ 0) (hb : (poly p).eval (b:ℝ) ≠ 0) :
    negativeSum p f g a b =
      ∑ t ∈ (poly p).roots.toFinset.filter (fun t => (a:ℝ) < t ∧ t < (b:ℝ)),
        if (poly f).eval t < 0 ∧ 0 < (poly g).eval t then (4:ℤ) else 0 := by
  simp only [negativeSum,query_eq p _ hab ha hb,poly_times,poly_pow,eval_mul,eval_pow,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => signs_eq _ _

end Witsenhausen.Score.Exact
