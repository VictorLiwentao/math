module
public import SolvedProblems.WetCircleUniform
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.TwoDim
@[expose] public section
noncomputable section
namespace WetHull.TwoCircles
open Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open Shell (Plane Sphere half)
def iso : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
def thirdZ : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def third : Circle := ⟨thirdZ,by
  change thirdZ∈Metric.sphere 0 1
  rw [Metric.mem_sphere,dist_zero_right]
  have sq : ‖thirdZ‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [thirdZ];nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  nlinarith [norm_nonneg thirdZ]⟩
def R (c : Circle) := (iso.trans (rotation c)).trans iso.symm
theorem first_or_third (z : ℂ) (one : ‖z‖=1) :
    (1:ℝ)/2≤z.re ∨ 1/2≤((third:ℂ)*z).re ∨ 1/2≤((third⁻¹:Circle)*z:ℂ).re := by
  have nc := Complex.sq_norm z
  rw [one,Complex.normSq_apply] at nc
  change _ ∨ _≤(thirdZ*z).re ∨ _≤((↑(third⁻¹:Circle):ℂ)*z).re
  rw [Circle.coe_inv_eq_conj,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change 1/2≤z.re ∨ 1/2≤(-1/2)*z.re-(Real.sqrt 3/2)*z.im ∨ 1/2≤(-1/2)*z.re-(-(Real.sqrt 3/2))*z.im
  by_contra! no
  obtain ⟨a,b,c⟩ := no
  have L : 0<1+z.re-Real.sqrt 3*z.im := by linarith
  have H : 0<1+z.re+Real.sqrt 3*z.im := by linarith
  have eq : (1+z.re-Real.sqrt 3*z.im)*(1+z.re+Real.sqrt 3*z.im)=(1+z.re)*(4*z.re-2) := by
    nlinarith [show (Real.sqrt 3*z.im)^2=3*z.im^2 by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]]
  have v := mul_pos L H
  rw [eq] at v
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤1+z.re) (by linarith : 4*z.re-2≤0))) v

theorem angle_rot (v z : Plane) (c : Circle) : ⟪v,R c z⟫_ℝ=((c:ℂ)*(iso z*conj (iso v))).re := by
  rw [←iso.inner_map_map v (R c z)]
  have e : iso (R c z)=(c:ℂ)*iso z := by simp [R]
  rw [e]
  change (((c:ℂ)*iso z)*conj (iso v)).re=_
  rw [mul_assoc]
theorem three_cover {x u z : Plane} (ux : ‖x‖≤1/2) (hz : ‖z‖=1) :
    z∈half x u ∨ R third z∈half x u ∨ R third⁻¹ z∈half x u := by
  by_cases ne : u=0
  · subst u;simp [half]
  let v := Shell.direction u ne
  let w := iso z*conj (iso (v:Plane))
  have wh : ‖w‖=1 := by simp [w,norm_mul,hz,Shell.unit]
  have base (y : Plane) (h : 1/2≤⟪(v:Plane),y⟫_ℝ) : y∈half x u := by
    have t := real_inner_le_norm (v:Plane) x
    rw [Shell.unit,one_mul] at t
    change 0≤⟪u,y-x⟫_ℝ
    rw [←Shell.self_direction u ne,real_inner_smul_left,inner_sub_right]
    exact mul_nonneg (norm_nonneg u) (by linarith)
  rcases first_or_third w wh with h|h|h
  · left;apply base
    rw [←iso.inner_map_map (v:Plane) z]
    exact h
  · right;left;apply base;rw [angle_rot];exact h
  · right;right;apply base;rw [angle_rot];exact h
theorem one_third_cap (x u : Plane) (hx : ‖x‖≤1/2) : 1/3≤(circle outer).real (half x u) := by
  let A := half x u
  let ν := circle outer
  have inv (c : Circle) : ν.real (R c ⁻¹' A)=ν.real A := by
    rw [←map_measureReal_apply (R c).continuous.measurable (Shell.half_meas _ _),uniform_circle]
  have cov : ∀ᵐ z ∂ν,z∈(A∪(R third ⁻¹' A))∪(R third⁻¹ ⁻¹' A) := by
    filter_upwards [support outer] with z hz
    rcases three_cover hx hz with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have u₁ := measureReal_union_le (μ:=ν) (A∪(R third ⁻¹' A)) (R third⁻¹ ⁻¹' A)
  have u₂ := measureReal_union_le (μ:=ν) A (R third ⁻¹' A)
  rw [cmp_true cov,inv] at u₁
  rw [inv] at u₂
  change 1/3≤ν.real A
  linarith

/-- The manuscript's explicit depth cutoff is one third of the outer weight. -/
theorem wet_below_third (p : Portion) {t : ℝ} (nonneg : 0≤t) (ht : t<(p:ℝ)/3) :
    wetMass (law p) t=(p:ℝ) :=
  wet_exact p one_third_cap nonneg (by linarith)
end WetHull.TwoCircles
