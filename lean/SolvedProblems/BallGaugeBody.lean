module
public import SolvedProblems.BallDensityCounterexamples
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set Real MeasureTheory

theorem gauge_nonnegative {k : ℕ} {p : ℝ} (hp : 0≤p) {f : Coordinates k→ℝ} (nn : ∀ z,0≤f z) (x) : 0≤gauge p f x := by
  apply rpow_nonneg
  apply mul_nonneg hp
  exact setIntegral_nonneg measurableSet_Ioi (fun r hr => mul_nonneg (rpow_nonneg hr.le _) (nn _))

theorem gauge_smul_pos {k : ℕ} {p c : ℝ} (hp : 0<p) (cp : 0<c) {f : Coordinates k→ℝ}
    (nn : ∀ z,0≤f z) (v : Coordinates k) : gauge p f (c • v)=c*gauge p f v := by
  have pt (r : ℝ) (h : r∈Ioi 0) : rayIntegrand p f (c • v) r=c^(-(p-1))*rayIntegrand p f v (c*r) := by
    unfold rayIntegrand
    rw [Real.mul_rpow cp.le h.le,smul_smul,mul_comm r c]
    rw [←mul_assoc,←mul_assoc,←rpow_add cp,neg_add_cancel,rpow_zero,one_mul]
  have total : (∫ r in Ioi 0,rayIntegrand p f (c • v) r)=c^(-p)*(∫ r in Ioi 0,rayIntegrand p f v r) := by
    rw [setIntegral_congr_fun measurableSet_Ioi pt,integral_const_mul,integral_comp_mul_left_Ioi _ 0 cp,mul_zero,smul_eq_mul,←mul_assoc,←rpow_neg_one,←rpow_add cp]
    congr 2
    ring
  have nonneg : 0≤p*∫ r in Ioi 0,rayIntegrand p f v r := mul_nonneg hp.le
    (setIntegral_nonneg measurableSet_Ioi (fun _ hr => mul_nonneg (rpow_nonneg hr.le _) (nn _)))
  unfold gauge
  rw [total,mul_left_comm p,mul_rpow (rpow_nonneg cp.le _) nonneg,←rpow_mul cp.le,show (-p)*(-(1/p))=1 by field_simp,rpow_one]

theorem ball_body_nonconvex {k : ℕ} {β p : ℝ} {f : Coordinates k→ℝ} (hp : 0<p)
    (h : densityWitness β p f) : ¬Convex ℝ {z | gauge p f z≤1} := by
  obtain ⟨_,nn,_,_,_,_,_,rays,x,y,bad⟩ := h
  have gx : x≠0 := by rintro rfl;simp only [zero_add] at bad;linarith [gauge_nonnegative hp.le nn 0]
  have gy : y≠0 := by rintro rfl;simp only [add_zero] at bad;linarith [gauge_nonnegative hp.le nn 0]
  let a := gauge p f x
  let b := gauge p f y
  have ap : 0<a := rpow_pos_of_pos (mul_pos hp (rays p hp x gx).2) _
  have bp : 0<b := rpow_pos_of_pos (mul_pos hp (rays p hp y gy).2) _
  have sp := add_pos ap bp
  intro convex
  have xm : a⁻¹ • x ∈ {z | gauge p f z≤1} := by
    change gauge p f (a⁻¹ • x)≤1
    rw [gauge_smul_pos hp (inv_pos.mpr ap) nn]
    exact (inv_mul_cancel₀ ap.ne').le
  have ym : b⁻¹ • y ∈ {z | gauge p f z≤1} := by
    change gauge p f (b⁻¹ • y)≤1
    rw [gauge_smul_pos hp (inv_pos.mpr bp) nn]
    exact (inv_mul_cancel₀ bp.ne').le
  have c := convex xm ym (div_nonneg ap.le sp.le) (div_nonneg bp.le sp.le)
    (show a/(a+b)+b/(a+b)=1 by field_simp)
  have expr : (a/(a+b)) • a⁻¹ • x+(b/(a+b)) • b⁻¹ • y=(a+b)⁻¹ • (x+y) := by
    rw [smul_add,smul_smul,smul_smul]
    congr 2 <;> field_simp
  rw [expr] at c
  change gauge p f ((a+b)⁻¹ • (x+y))≤1 at c
  rw [gauge_smul_pos hp (inv_pos.mpr sp) nn,←div_eq_inv_mul,div_le_one sp] at c
  exact bad.not_ge c
end SharpBallBody
