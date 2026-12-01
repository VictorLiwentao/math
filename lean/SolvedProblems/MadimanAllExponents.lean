module

public import SolvedProblems.MadimanLpKernel

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open Real Set

theorem positive_scales {d : ℝ} (hd : 0<d) (hd' : d≤1) :
    let t:=d/100
    let a:=2-d/2
    let M:=2-d
    exp (t*M)<2/(1+exp (-(t*(2*a)))) := by
  let t:=d/100
  let a:=2-d/2
  let M:=2-d
  have ht : 0<t := by dsimp [t];positivity
  have a0 : 0<a := by dsimp [a];linarith
  have M0 : 0<M := by dsimp [M];linarith
  have small : t*(2*a*M)<a-M := by
    have k:=mul_le_mul (show a≤2 by dsimp [a];linarith) (show M≤2 by dsimp [M];linarith) M0.le (by norm_num : (0:ℝ)≤2)
    have c:=mul_le_mul_of_nonneg_left k ht.le
    change t*(2*a*M)<(2-d/2)-(2-d)
    dsimp only [t] at *
    linarith only [c,hd]
  have denom : 0<1+t*(2*a) := by positivity
  have rational : (1+1/(1+t*(2*a)))/2<1-t*M := by
    field_simp [denom.ne']
    nlinarith only [mul_lt_mul_of_pos_right small ht]
  have ke : exp (-(t*(2*a)))≤1/(1+t*(2*a)) := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le denom
    linarith only [add_one_le_exp (t*(2*a))]
  have sep : (1+exp (-(t*(2*a))))/2<exp (-(t*M)) := by
    linarith only [ke,rational,add_one_le_exp (-(t*M))]
  rw [exp_neg (t*M),inv_eq_one_div,lt_div_iff₀ (exp_pos _)] at sep
  change exp (t*M)<2/(1+exp (-(t*(2*a))))
  rw [lt_div_iff₀ (by positivity)]
  linarith only [sep]

theorem rectangle_axis {p a e t : ℝ} (hp : 1<p) (hp' : p≤2) (ha : 0≤a) (ha' : a≤2)
    (he : 0≤e) (he' : e≤2) (ht : 0≤t) (b : Bool) :
    2/(1+exp (-(t*(2*a))))≤pQuantity b p (rect a e) t ∧
    2/(1+exp (-(t*(2*a))))≤pQuantity b p (rect e a) t := by
  have hp0 : 0<p := by linarith
  have axis:=axis_norm hp0 (2*a)
  rw [abs_of_nonneg (by positivity)] at axis
  constructor
  · apply two_point ht (by positivity) b (p_expanded hp hp' ha' he') (⟨a,0⟩ : ℂ) ⟨-a,0⟩
    · simp [rect,abs_of_nonneg ha,he]
    · simp [rect,abs_of_nonneg ha,he]
    · convert axis.1 using 2
      apply Complex.ext <;> simp <;> ring
    · exact hp0
  · apply two_point ht (by positivity) b (p_expanded hp hp' he' ha') (⟨0,a⟩ : ℂ) ⟨0,-a⟩
    · simp [rect,abs_of_nonneg ha,he]
    · simp [rect,abs_of_nonneg ha,he]
    · convert axis.2 using 2
      apply Complex.ext <;> simp <;> ring
    · exact hp0

/-- The geometric-mean inequality fails in every plane ℓp, 1 < p ≤ 2, for the very same
full-dimensional perpendicular boxes in the magnitude and maximum-diversity conclusions. -/
theorem all_exponents {p : ℝ} (hp : 1<p) (hp' : p≤2) :
    ∃ e t : ℝ, 0<e ∧ e<1 ∧ 0<t ∧ midpoints (rect (2-e) e) (rect e (2-e))=rect 1 1 ∧
    ∀ F∈({lpMagnitude p,lpMaximumDiversity p} : Set (Set ℂ→ℝ→ℝ)),
      F (rect 1 1) t < √(F (rect (2-e) e) t*F (rect e (2-e)) t) := by
  let d:=coefficient p/48
  let e:=d/2
  let t:=d/100
  have hd : 0<d := by dsimp [d,coefficient];linarith
  have hd' : d≤1 := by dsimp [d,coefficient];linarith
  have he : 0<e := by dsimp [e];positivity
  have he' : e<1 := by dsimp [e];linarith
  have ht : 0<t := by dsimp [t];positivity
  have ha : 0≤2-e := by linarith
  have sep:=positive_scales hd hd'
  change exp (t*(2-d))<2/(1+exp (-(t*(2*(2-e))))) at sep
  have sqB : pEnergyBound p (rect 1 1) (2-d) := by intro n x a hx;exact lp_gap hp hp' x a hx
  have v (b : Bool) : pQuantity b p (rect 1 1) t<√(pQuantity b p (rect (2-e) e) t*pQuantity b p (rect e (2-e)) t) := by
    have up:=csSup_le (s:=pRatios b p (rect 1 1) t) ⟨0,Or.inl rfl⟩ (p_upper b sqB ht.le)
    have ⟨l,r⟩:=rectangle_axis hp hp' ha (by linarith) he.le (by linarith) ht.le b
    apply lt_of_le_of_lt up
    apply sep.trans_le
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul l r (by positivity) (le_trans (by positivity) l)
  refine ⟨e,t,he,he',ht,midpoint_rect ha he.le (by ring),?_⟩
  rintro F (rfl|h)
  · exact v false
  · rcases Set.mem_singleton_iff.mp h with rfl;exact v true

end RectangleMagnitude
