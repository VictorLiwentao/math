module
public import SolvedProblems.WitsenhausenStripBudget
public import SolvedProblems.WitsenhausenEnumeration

/-! Coordinate bisection with closed boxes and an exact existential feasibility test. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {m : ℕ}

structure Box (m : ℕ) where
  mid : Fin m → ℚ
  rad : Fin m → ℚ

namespace Box

def Inside (b : Box m) (x : Fin m → ℝ) := ∀ i, |x i - b.mid i| ≤ (b.rad i:ℝ)

def left (b : Box m) (i : Fin m) : Box m :=
  ⟨Function.update b.mid i (b.mid i-b.rad i/2),Function.update b.rad i (b.rad i/2)⟩

def right (b : Box m) (i : Fin m) : Box m :=
  ⟨Function.update b.mid i (b.mid i+b.rad i/2),Function.update b.rad i (b.rad i/2)⟩

theorem halves {b : Box m} {x : Fin m → ℝ} (h : b.Inside x) (i : Fin m) :
    (b.left i).Inside x ∨ (b.right i).Inside x := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h i)
  rcases le_total (x i) (b.mid i:ℝ) with e|e
  · left
    intro j
    by_cases he : j = i
    · subst j
      simp only [left,Function.update_self,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,abs_le]
      constructor <;> linarith
    simpa [left,he] using h j
  right
  intro j
  by_cases he : j = i
  · subst j
    simp only [right,Function.update_self,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,abs_le]
    constructor <;> linarith
  simpa [right,he] using h j

def narrow (test : Box m → Bool) (i : Fin m) (b : Box m) : Box m :=
  if test (b.left i) then b.left i else b.right i

def coordinate (test : Box m → Bool) (i : Fin m) : ℕ → Box m → Box m
  | 0, b => b
  | k+1, b => narrow test i (coordinate test i k b)

def shrink (test : Box m → Bool) (k : ℕ) (b : Box m) : List (Fin m) → Box m
  | [] => b
  | i::is => coordinate test i k (shrink test k b is)

variable {P : (Fin m → ℝ) → Prop} {test : Box m → Bool}

def Decides (P : (Fin m → ℝ) → Prop) (test : Box m → Bool) :=
  ∀ b, test b = true ↔ ∃ x, P x ∧ b.Inside x

variable (ht : Decides P test)
include ht in
theorem narrow_ok (i : Fin m) {b : Box m} (h : test b = true) :
    test (narrow test i b) = true := by
  obtain ⟨x,hx,he⟩ := (ht _).mp h
  rw [narrow]
  split
  next h => exact h
  next h =>
    exact (ht _).mpr ⟨x,hx,(halves he i).resolve_left (fun e => h ((ht _).mpr ⟨x,hx,e⟩))⟩

include ht in
theorem coordinate_ok (i : Fin m) (k : ℕ) {b : Box m} (h : test b = true) :
    test (coordinate test i k b) = true := by
  induction k with
  | zero => exact h
  | succ k ih => exact narrow_ok ht i ih

include ht in
theorem shrink_ok (k : ℕ) (is : List (Fin m)) {b : Box m} (h : test b = true) :
    test (shrink test k b is) = true := by
  induction is with
  | nil => exact h
  | cons i is ih => exact coordinate_ok ht i k ih

theorem coordinate_rad (test : Box m → Bool) (i j : Fin m) (k : ℕ) (b : Box m) :
    (coordinate test i k b).rad j = if j = i then b.rad j*(1/2:ℚ)^k else b.rad j := by
  induction k with
  | zero => simp [coordinate]
  | succ k ih =>
    rw [coordinate,narrow]
    by_cases h : j = i
    · subst j
      split <;> simp [left,right,ih,pow_succ] <;> ring
    split <;> simp [left,right,h,ih]

theorem shrink_rad (test : Box m → Bool) (k : ℕ) (b : Box m)
    (is : List (Fin m)) (hn : is.Nodup) (j : Fin m) :
    (shrink test k b is).rad j = if j ∈ is then b.rad j*(1/2:ℚ)^k else b.rad j := by
  induction is with
  | nil => simp [shrink]
  | cons i is ih =>
    rw [List.nodup_cons] at hn
    rw [shrink,coordinate_rad,ih hn.2]
    by_cases h : j = i
    · subst j; simp [hn.1]
    simp [h]

def initial (B n m : ℕ) : Box m := ⟨fun _ => 0,fun _ => Exact.capQ B n⟩

def depth (B n : ℕ) := 64*rNat B n^2+256*rNat B n^2+1

def extract (B n : ℕ) (test : Box m → Bool) : Fin m → ℚ :=
  (shrink test (depth B n) (initial B n m) (List.finRange m)).mid

theorem precision (B n : ℕ) :
    Exact.capQ B n * (1/2:ℚ)^depth B n = xiQ B n / 2 := by
  rw [depth,pow_succ,←mul_assoc,pow_add,←mul_assoc,Exact.capQ,div_pow,one_pow,mul_one_div,mul_one_div,
    div_self (by positivity),one_mul,xiQ]

include ht in
theorem extract_half {B n : ℕ}
    (h : ∃ x, P x ∧ ∀ i, |x i| ≤ cap B n) :
    ∃ x, P x ∧ ∀ i, |x i - extract B n test i| ≤ xi B n / 2 := by
  obtain ⟨x,hp,hx⟩ := h
  have hi : test (initial B n m) = true :=
    (ht _).mpr ⟨x,hp,by simpa [Inside,initial,Exact.capQ_cast]⟩
  obtain ⟨y,hy,he⟩ := (ht _).mp (shrink_ok ht (depth B n) (List.finRange m) hi)
  refine ⟨y,hy,fun i => ?_⟩
  have hh := he i
  rw [shrink_rad _ _ _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange i)] at hh
  change _ ≤ ((Exact.capQ B n * (1/2:ℚ)^depth B n : ℚ):ℝ) at hh
  rw [precision,Rat.cast_div,Rat.cast_ofNat] at hh
  exact hh

include ht in
theorem extract_spec {B n : ℕ}
    (h : ∃ x, P x ∧ ∀ i, |x i| ≤ cap B n) :
    ∃ x, P x ∧ ∀ i, |x i - extract B n test i| ≤ xi B n := by
  obtain ⟨x,hx,he⟩ := extract_half ht h
  exact ⟨x,hx,fun i => (he i).trans (half_le_self (xi_pos B n).le)⟩

end Box

end Witsenhausen.Score.Search
