module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace SchattenScale
open Finset Matrix
variable {n : ℕ}

/-- The Schatten norm of a Hermitian matrix, expressed through its real eigenvalues. -/
def schatten {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (p : ℝ) : ℝ :=
  (∑ i, |hH.eigenvalues i|^p)^(p⁻¹)

/-- A second-moment lower bound and a uniform spectral cap give dimension-free
two-sided bounds on the normalized spectral p-moment for every real p>0. -/
theorem moment_bounds (r : Fin n→ℝ) {a C δ p : ℝ} (hn : 0<n)
    (ha : 0<a) (hC : 0<C) (hp : 0<p) (hr : ∀i,0≤r i) (cap : ∀i,r i≤C)
    (second : n*δ ≤ ∑i,(r i)^2) :
    (δ-a^2)*a^p/C^2 ≤ (∑i,(r i)^p)/(n:ℝ) ∧ (∑i,(r i)^p)/(n:ℝ) ≤ C^p := by
  have np : 0<(n:ℝ):=by exact_mod_cast hn
  have ap:=Real.rpow_pos_of_pos ha p
  have cp : 0<C^2:=sq_pos_of_pos hC
  have point (i : Fin n) : (r i)^2*a^p ≤ a^2*a^p+C^2*(r i)^p := by
    by_cases small : r i≤a
    · have sq : (r i)^2≤a^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr small) (add_nonneg (hr i) ha.le)]
      exact (mul_le_mul_of_nonneg_right sq ap.le).trans (le_add_of_nonneg_right (mul_nonneg cp.le (Real.rpow_nonneg (hr i) _)))
    · have sq : (r i)^2≤C^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr (cap i)) (add_nonneg (hr i) hC.le)]
      have power:=Real.rpow_le_rpow ha.le (le_of_not_ge small) hp.le
      exact (mul_le_mul sq power ap.le cp.le).trans (le_add_of_nonneg_left (by positivity))
  have total:=sum_le_sum (s:=univ) (fun i _=>point i)
  rw [←sum_mul,sum_add_distrib,←mul_sum] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [←Finset.mul_sum] at total
  constructor
  · rw [le_div_iff₀ np]
    rw [div_mul_eq_mul_div, div_le_iff₀ cp]
    have mass:=mul_le_mul_of_nonneg_right second ap.le
    nlinarith [mass]
  · rw [div_le_iff₀ np]
    have upper:=sum_le_sum (s:=univ) (fun i _=>Real.rpow_le_rpow (hr i) (cap i) hp.le)
    simpa [mul_comm] using upper

/-- Exact normalization of the Schatten norm by s n^(1/p). -/
theorem normalize {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {s p : ℝ}
    (hn : 0<n) (hs : 0<s) (hp : 0<p) :
    schatten hH p /(s*(n:ℝ)^(p⁻¹))=
      ((∑i,(|hH.eigenvalues i|/s)^p)/(n:ℝ))^(p⁻¹) := by
  have np : 0<(n:ℝ):=by exact_mod_cast hn
  simp_rw [Real.div_rpow (abs_nonneg _) hs.le p]
  rw [←sum_div,div_div,Real.div_rpow (sum_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _))
    (mul_nonneg (Real.rpow_nonneg hs.le _) np.le),Real.mul_rpow (Real.rpow_nonneg hs.le _) np.le,
    ←Real.rpow_mul hs.le,mul_inv_cancel₀ hp.ne',Real.rpow_one]
  rfl

/-- The typical spectral-scale estimate used for fixed-order GUE deviations.
The assumptions describe the deterministic event in the manuscript through
the largest absolute eigenvalue and the sum of squared eigenvalues. -/
theorem typical_scale {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {a C δ p : ℝ} (hn : 0<n) (ha : 0<a) (hC : 0<C) (hp : 0<p) (gap : a^2<δ)
    (cap : ∀i,|hH.eigenvalues i|/Real.sqrt n≤C)
    (second : n*δ ≤ ∑i,(|hH.eigenvalues i|/Real.sqrt n)^2) :
    0<((δ-a^2)*a^p/C^2)^(p⁻¹) ∧
    ((δ-a^2)*a^p/C^2)^(p⁻¹) ≤ schatten hH p/(Real.sqrt n*(n:ℝ)^(p⁻¹)) ∧
    schatten hH p/(Real.sqrt n*(n:ℝ)^(p⁻¹)) ≤ C := by
  have hs : 0<Real.sqrt (n:ℝ):=Real.sqrt_pos_of_pos (by exact_mod_cast hn)
  let r (i : Fin n):=|hH.eigenvalues i|/Real.sqrt n
  have nonneg (i : Fin n) : 0≤r i:=div_nonneg (abs_nonneg _) hs.le
  have b:=moment_bounds r hn ha hC hp nonneg cap second
  have low : 0<(δ-a^2)*a^p/C^2:=by positivity
  rw [normalize hH hn hs hp]
  refine ⟨Real.rpow_pos_of_pos low _,Real.rpow_le_rpow low.le b.1 (inv_pos.mpr hp).le,?_⟩
  have upper:=Real.rpow_le_rpow (div_nonneg (sum_nonneg (fun i _=>Real.rpow_nonneg (nonneg i) p)) (by positivity)) b.2 (inv_pos.mpr hp).le
  simpa only [←Real.rpow_mul hC.le,mul_inv_cancel₀ hp.ne',Real.rpow_one,r] using upper

end SchattenScale
