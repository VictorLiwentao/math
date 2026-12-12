module
public import SolvedProblems.WitsenhausenProgram
public import SolvedProblems.WitsenhausenTauTarski

/-! Transfer the executable dense operations to Mathlib polynomials over ℝ.
The leading coefficient computation ignores arbitrary zero padding. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial

noncomputable def poly : Uni → ℝ[X]
  | [] => 0
  | a::p => C (a:ℝ) + X * poly p

theorem eval_poly (p : Uni) (t : ℝ) : (poly p).eval t = val real t p := by
  induction p with
  | nil => simp [poly,val]
  | cons a p ih => simp [poly,val,ih,real]

@[simp] theorem poly_times (p q : Uni) : poly (times p q) = poly p * poly q := by
  apply Polynomial.funext
  intro t
  simp only [eval_mul,eval_poly,Sound.prod]

@[simp] theorem poly_minus (p q : Uni) : poly (minus p q) = poly p - poly q := by
  apply Polynomial.funext
  intro t
  simp only [eval_sub,eval_poly,val_sub]

@[simp] theorem poly_lit (c : ℚ) : poly (lit c) = C (c:ℝ) := by
  change poly [c] = _
  simp [poly]

@[simp] theorem poly_var : poly variableX = X := by
  apply Polynomial.funext
  intro t
  rw [eval_poly,val_X,eval_X]

@[simp] theorem poly_pow (p : Uni) (k : ℕ) : poly (power p k) = poly p ^ k := by
  induction k <;> simp_all [power,pow_succ]

@[simp] theorem poly_diff (p : Uni) : poly (diff p) = derivative (poly p) := by
  apply Polynomial.funext
  intro t
  rw [eval_poly,←Polynomial.deriv]
  simp only [eval_poly]
  exact (hasDeriv real p t).deriv.symm

/-- Degree and leading coefficient, with the pair (0,0) for zero. -/
def headInfo : Uni → ℕ × ℚ
  | [] => (0,0)
  | c::p =>
    let e := headInfo p
    if e.2 = 0 then (0,c) else (e.1+1,e.2)

theorem info (p : Uni) : (headInfo p).1 = (poly p).natDegree ∧
    ((headInfo p).2:ℝ) = (poly p).leadingCoeff := by
  induction p with
  | nil => simp [headInfo,poly]
  | cons a p ih =>
    rw [headInfo,poly]
    by_cases h : (headInfo p).2 = 0
    · have hz : poly p = 0 := leadingCoeff_eq_zero.mp (ih.2.symm.trans (by simp [h]))
      simp [h,hz]
    have hn : poly p ≠ 0 := by
      intro he
      apply h
      have := ih.2
      rw [he,leadingCoeff_zero] at this
      exact_mod_cast this
    have hd : (C (a:ℝ)).degree < (X*poly p).degree :=
      degree_lt_degree (by rw [natDegree_C,natDegree_X_mul hn]; omega)
    simp [h,natDegree_C_add,natDegree_X_mul hn,leadingCoeff_add_of_degree_lt hd,
      leadingCoeff_mul,ih.1,ih.2]

theorem head_zero (p : Uni) : (headInfo p).2 = 0 ↔ poly p = 0 := by
  rw [←leadingCoeff_eq_zero,←(info p).2]
  norm_cast

end Witsenhausen.Score.Exact
