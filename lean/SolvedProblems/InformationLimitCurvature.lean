module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace InformationLimits
open Real Filter Set Topology
/-- Quadratic expansion valid also at zero, where Lean sets a real quotient by zero to zero. -/
def expError (z : ℝ) := (exp z-1-z-z^2/2)/z^2

theorem expError_limit : Tendsto expError (𝓝 0) (𝓝 0) := by
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  refine h.congr (fun z => ?_)
  simp [expError,Finset.sum_range_succ,Nat.factorial]
  ring

theorem expError_eq (z : ℝ) : expError z*z^2 = exp z-1-z-z^2/2 := by
  by_cases hz : z=0
  · simp [hz,expError]
  · unfold expError; field_simp

theorem exp_quadratic_limit {t u : ℕ→ℝ} {v : ℝ} (ht : Tendsto t atTop (𝓝 0))
    (nz : ∀ n,t n≠0) (hu : Tendsto u atTop (𝓝 v)) (a : ℝ) :
    Tendsto (fun n => (exp (t n*a+(t n)^2*u n)-1-t n*a)/(t n)^2)
      atTop (𝓝 (v+a^2/2)) := by
  let b n := a+t n*u n
  have hb : Tendsto b atTop (𝓝 a) := by simpa [b] using (tendsto_const_nhds (x:=a)).add (ht.mul hu)
  have he : Tendsto (fun n => expError (t n*b n)) atTop (𝓝 0) := by
    apply expError_limit.comp
    simpa using ht.mul hb
  have res := (hu.add ((hb.pow 2).div_const 2)).add (he.mul (hb.pow 2))
  simp only [zero_mul,add_zero] at res
  refine res.congr (fun n => ?_)
  have q := expError_eq (t n*b n)
  have uq : t n*b n=t n*a+(t n)^2*u n := by dsimp [b];ring
  rw [← uq]
  apply (eq_div_iff (pow_ne_zero _ (nz n))).2
  dsimp [b] at *
  nlinarith only [q]

/-- Pointwise limits of finite log-densities inherit the full Gaussian curvature from the
concavity of the exponentially tilted roots, without distributional smoothness hypotheses. -/
theorem gaussian_curvature_of_profile {s : Set ℝ} (cs : Convex ℝ s)
    {t : ℕ→ℝ} (pos : ∀ n,0<t n) (ht : Tendsto t atTop (𝓝 0))
    {l : ℝ→ℝ} {u : ℕ→ℝ→ℝ} {D : ℕ→Set ℝ}
    (domain : ∀ x∈s,∀ᶠ n in atTop,x∈D n)
    (profile : ∀ n,ConcaveOn ℝ (D n) (fun x=>exp (t n*x+(t n)^2*u n x)))
    (lim : ∀ x∈s,Tendsto (fun n=>u n x) atTop (𝓝 (l x))) :
    ConcaveOn ℝ s (fun x=>l x+x^2/2) := by
  refine ⟨cs,?_⟩
  intro x hx y hy a b ha hb hab
  let z := a*x+b*y
  have hz : z∈s := cs hx hy ha hb hab
  have neq := fun n => (pos n).ne'
  let F (x : ℝ) n := (exp (t n*(x-z)+(t n)^2*u n x)-1-t n*(x-z))/(t n)^2
  have L (x : ℝ) (h : x∈s) : Tendsto (F x) atTop (𝓝 (l x+(x-z)^2/2)) :=
    exp_quadratic_limit ht neq (lim x h) (x-z)
  have ev : ∀ᶠ n in atTop, a*F x n+b*F y n≤F z n := by
    filter_upwards [domain x hx,domain y hy] with n hxn hyn
    have h := (profile n).2 hxn hyn ha hb hab
    change a*exp (t n*x+(t n)^2*u n x)+b*exp (t n*y+(t n)^2*u n y)
      ≤exp (t n*z+(t n)^2*u n z) at h
    have tr (w : ℝ) : exp (t n*(w-z)+(t n)^2*u n w)=exp (t n*w+(t n)^2*u n w)*exp (-(t n*z)) := by
      rw [← exp_add];congr 1;ring
    have h' := mul_le_mul_of_nonneg_right h (exp_pos (-(t n*z))).le
    dsimp only [F]
    rw [tr x,tr y,tr z]
    simp only [mul_div_assoc',←add_div]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos (pos n))).mpr
    have cancel : a*(x-z)+b*(y-z)=0 := by dsimp [z];linear_combination -(a*x+b*y)*hab
    nlinarith only [show a*(exp (t n*x+(t n)^2*u n x)*exp (-(t n*z)))+
        b*(exp (t n*y+(t n)^2*u n y)*exp (-(t n*z)))≤exp (t n*z+(t n)^2*u n z)*exp (-(t n*z)) by
          simpa only [add_mul,mul_assoc] using h',
      hab,show t n*(a*(x-z)+b*(y-z))=0 by rw [cancel,mul_zero]]
  have h := le_of_tendsto_of_tendsto (((L x hx).const_mul a).add ((L y hy).const_mul b)) (L z hz) ev
  simp only [sub_self,zero_pow (by decide : 2≠0),zero_div,add_zero] at h
  change a*(l x+x^2/2)+b*(l y+y^2/2)≤l z+z^2/2
  have e : a*(x-z)^2+b*(y-z)^2 = a*x^2+b*y^2-z^2 := by
    dsimp [z]
    linear_combination (a*x+b*y)^2*hab
  linarith

end InformationLimits
