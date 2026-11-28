module

public import SolvedProblems.RootedEnumeratorModel
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RootedEnumerator

open Polynomial

/-- A polynomial antiderivative for the difference between a value at `x` and
at `ζx`, omitting the resonant term of degree `n`. -/
noncomputable def geometricIntegral (ζ : ℂ) (n : ℕ) (h : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range n, monomial i (h.coeff i / (1-ζ^i))

theorem coefficient_integral (ζ : ℂ) (n : ℕ) (h : ℂ[X]) (i : ℕ) :
    (geometricIntegral ζ n h).coeff i = if i < n then h.coeff i / (1-ζ^i) else 0 := by
  classical
  simp [geometricIntegral,finsetSum_coeff,coeff_monomial,eq_comm]

theorem degree_integral_le (ζ : ℂ) (n : ℕ) (h : ℂ[X]) :
    (geometricIntegral ζ n h).natDegree ≤ h.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coefficient_integral,coeff_eq_zero_of_natDegree_lt hi]

theorem eval_integral (ζ : ℂ) (n : ℕ) (h : ℂ[X]) (u : ℂ) :
    (geometricIntegral ζ n h).eval u = ∑ i ∈ Finset.range n, (h.coeff i / (1-ζ^i)) * u^i := by
  simp [geometricIntegral,eval_finsetSum]

theorem integral_step {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (h : ℂ[X])
    (hh : h.natDegree ≤ n) (hzero : h.coeff 0 = 0) (u : ℂ) :
    (geometricIntegral ζ n h).eval u - (geometricIntegral ζ n h).eval (ζ*u) =
      h.eval u - h.coeff n * u^n := by
  rw [eval_integral,eval_integral,← Finset.sum_sub_distrib,eval_eq_sum_range' (n := n+1) (by omega) u,
    Finset.sum_range_succ,add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hi₀ : i = 0
  · subst i
    simp [hzero]
  · have hne : 1-ζ^i ≠ 0 := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hi₀ (Finset.mem_range.mp hi)).symm
    rw [mul_pow]
    field_simp

/-- Appending the prescribed constant fixes the polynomial's value at one. -/
noncomputable def normalize (p : ℂ[X]) (a : ℂ) : ℂ[X] := p + C (a - p.eval 1)

theorem normalize_at_one (p : ℂ[X]) (a : ℂ) : (normalize p a).eval 1 = a := by
  simp [normalize]

theorem normalize_step (p : ℂ[X]) (a u v : ℂ) :
    (normalize p a).eval u - (normalize p a).eval v = p.eval u - p.eval v := by
  simp [normalize]

theorem normalize_coeff_pos (p : ℂ[X]) (a : ℂ) {d : ℕ} (hd : d ≠ 0) :
    (normalize p a).coeff d = p.coeff d := by simp [normalize,coeff_C,hd]

theorem degree_normalize_le (p : ℂ[X]) (a : ℂ) : (normalize p a).natDegree ≤ p.natDegree := by
  exact (natDegree_add_le ..).trans (by simp)

end RootedEnumerator
