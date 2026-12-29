module

public import SolvedProblems.MadimanInterpolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace RectangleMagnitude
open Set Real

def profile (p r : ℝ) := (1+r^p)^(1/p)
def gradient (p r : ℝ) := r^(p-1)*(1+r^p)^(1/p-1)
def curvature (p r : ℝ) := (p-1)*r^(p-2)*(1+r^p)^(1/p-2)
def coefficient (p : ℝ) := p-1
def residual (p r : ℝ) := profile p r-coefficient p*profile 2 r

theorem profile_deriv {p r : ℝ} (hp : 1<p) (hr : 0≤r) : HasDerivAt (profile p) (gradient p r) r := by
  have hpos : 0<1+r^p := by positivity
  have h := ((Real.hasDerivAt_rpow_const (x:=r) (p:=p) (Or.inr hp.le)).const_add 1).rpow_const (p:=1/p) (Or.inl hpos.ne')
  convert h using 1 <;> try rfl
  unfold gradient
  field_simp [show p≠0 by linarith]

theorem gradient_deriv {p r : ℝ} (hp : 1<p) (hr : 0<r) : HasDerivAt (gradient p) (curvature p r) r := by
  let A:=1+r^p
  have apos : 0<A := by dsimp [A];positivity
  have hp0 : p≠0 := by linarith
  have h₁ := Real.hasDerivAt_rpow_const (x:=r) (p:=p-1) (Or.inl hr.ne')
  have h₂ := ((Real.hasDerivAt_rpow_const (x:=r) (p:=p) (Or.inl hr.ne')).const_add 1).rpow_const (p:=1/p-1) (Or.inl apos.ne')
  convert h₁.mul h₂ using 1 <;> try rfl
  change curvature p r = (p-1)*r^(p-1-1)*A^(1/p-1)+r^(p-1)*(p*r^(p-1)*(1/p-1)*A^(1/p-1-1))
  have pows : r^(p-1)*r^(p-1) = r^(p-2)*r^p := by
    rw [←Real.rpow_add hr,←Real.rpow_add hr];congr 1;ring
  have base : A^(1/p-1)=A^(1/p-2)*A := by
    rw [←Real.rpow_add_one apos.ne'];congr 1;ring
  rw [base,show p-1-1=p-2 by ring,show 1/p-1-1=1/p-2 by ring]
  unfold curvature
  change (p-1)*r^(p-2)*A^(1/p-2)=_
  have coef : p*(1/p-1)=1-p := by field_simp [hp0]
  rw [show r^(p-1)*(p*r^(p-1)*(1/p-1)*A^(1/p-2))=(1-p)*(r^(p-1)*r^(p-1))*A^(1/p-2) by rw [←coef];ring,pows]
  dsimp only [A];ring

theorem curvature_gap {p r : ℝ} (hp : 1<p) (hp' : p≤2) (hr : r∈Ioo 0 1) :
    0≤curvature p r-coefficient p*curvature 2 r := by
  have h := hr.1
  have h1 := hr.2.le
  have pp : 0 < p := by linarith
  let a := (2-p)/2
  -- The two numbers r^a and r^(a+p) are at most one; their product is r².
  have ua := Real.rpow_le_one h.le h1 (show 0 ≤ a by unfold a; linarith)
  have ub := Real.rpow_le_one h.le h1 (show 0 ≤ a+p by unfold a; linarith)
  have pair : r^a * (1 + r^p) ≤ 1 + r^(2:ℝ) := by
    rw [mul_add, mul_one, ← Real.rpow_add h]
    have he : r^a * r^(a+p) = r^(2:ℝ) := by
      rw [← Real.rpow_add h, show a + (a+p) = 2 by unfold a; ring]
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr ub)]
  have u : 0 < 1 + r^p := by positivity
  have hb := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos h a) u) pair
    (show (1:ℝ)/2-2 ≤ 0 by norm_num)
  rw [Real.mul_rpow (Real.rpow_nonneg h.le _) u.le, ←Real.rpow_mul h.le] at hb
  have x := Real.rpow_le_rpow_of_exponent_ge h h1 (show p-2 ≤ a*(1/2-2) by unfold a; linarith)
  have y := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+r^p by linarith [Real.rpow_nonneg h.le p])
    (show 1/2-2 ≤ 1/p-2 by linarith [one_div_le_one_div_of_le pp hp'])
  have z := hb.trans (mul_le_mul x y (by positivity) (by positivity))
  simp only [curvature, coefficient, show (2:ℝ)-2=0 by norm_num, Real.rpow_zero, mul_one,
    show (2:ℝ)-1=1 by norm_num, one_mul]
  rw [mul_assoc]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hp.le))

theorem residual_convex {p : ℝ} (hp : 1<p) (hp' : p≤2) : ConvexOn ℝ (Icc 0 1) (residual p) := by
  have d {r} (hr : 0≤r) := (profile_deriv hp hr).sub ((profile_deriv (by norm_num : (1:ℝ)<2) hr).const_mul (coefficient p))
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fun r => gradient p r-coefficient p*gradient 2 r)
    (f'':=fun r => curvature p r-coefficient p*curvature 2 r) (convex_Icc ..)
  · intro r hr;exact (d hr.1).continuousAt.continuousWithinAt
  · rw [interior_Icc];intro r hr;exact (d hr.1.le).hasDerivWithinAt
  · rw [interior_Icc];intro r hr
    exact ((gradient_deriv hp hr.1).sub ((gradient_deriv (by norm_num : (1:ℝ)<2) hr.1).const_mul (coefficient p))).hasDerivWithinAt
  · rw [interior_Icc];exact fun r hr => curvature_gap hp hp' hr

theorem profile_endpoint {p : ℝ} : gradient p 1=profile p 1/2 := by
  simp [gradient,profile,Real.rpow_sub_one (by norm_num : (2:ℝ)≠0),one_add_one_eq_two]

theorem residual_endpoints {p : ℝ} (hp : 1<p) :
    HasDerivAt (residual p) 0 0 ∧ HasDerivAt (residual p) (residual p 1/2) 1 := by
  have d {r} (hr : 0≤r) := (profile_deriv hp hr).sub ((profile_deriv (by norm_num : (1:ℝ)<2) hr).const_mul (coefficient p))
  constructor
  · have h0 := d (r:=0) le_rfl
    change HasDerivAt (residual p) _ _ at h0
    simpa [gradient,Real.zero_rpow (by linarith : p-1≠0),show (2:ℝ)-1=1 by norm_num] using h0
  · convert d (r:=1) (by norm_num) using 1 <;> try rfl
    rw [profile_endpoint,profile_endpoint];unfold residual;ring

theorem residual_mono {p : ℝ} (hp : 1<p) (hp' : p≤2) : MonotoneOn (residual p) (Icc 0 1) := by
  let f:=residual p
  have cv:=residual_convex hp hp'
  have nonneg {x:ℝ} (hx : x∈Icc 0 1) (pos : 0<x) : 0≤(f x-f 0)/(x-0) := by
    simpa [slope_def_field] using cv.le_slope_of_hasDerivAt (by simp) hx pos (residual_endpoints hp).1
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · rfl
  have h : 0≤(f y-f x)/(y-x) := by
    rcases hx.1.eq_or_lt with h|h
    · subst x;exact nonneg hy hxy
    · exact (nonneg hx h).trans (cv.slope_mono_adjacent (by simp) hy h hxy)
  exact sub_nonneg.mp (by simpa only [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hxy))] using (mul_nonneg h (sub_pos.mpr hxy).le))

end RectangleMagnitude
