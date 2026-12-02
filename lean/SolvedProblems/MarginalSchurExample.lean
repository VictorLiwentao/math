module
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace MarginalSchurExample
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

def U (k x y : ℝ) := y^2/2 + x * Real.sin (k*y) + x^2
def marginal (k x : ℝ) := -Real.log (∫ y : ℝ, Real.exp (-U k x y))
def schur (k x y : ℝ) := iteratedDeriv 2 (fun a => U k a y) x -
  (deriv (fun z => deriv (fun a => U k a z) x) y)^2 / iteratedDeriv 2 (U k x) y

abbrev γ := gaussianReal 0 1
def score (k y : ℝ) := -Real.sin (k*y)

private theorem full_exp (k : ℝ) : integrableExpSet (score k) γ = univ := by
  apply eq_univ_of_forall
  intro t
  change Integrable (fun y => Real.exp (t * score k y)) γ
  refine Integrable.of_bound (by unfold score;fun_prop) (Real.exp |t|) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |t * score k y| := le_abs_self _
    _ ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by simp [score,Real.abs_sin_le_one])

private theorem characteristic (a : ℝ) :
    (∫ y, Real.cos (a*y) ∂γ) = Real.exp (-a^2/2) ∧ (∫ y, Real.sin (a*y) ∂γ) = 0 := by
  let f : ℝ → ℂ := fun y => Complex.exp ((a*y : ℝ) * Complex.I)
  have fi : Integrable f γ := Integrable.of_bound (by dsimp [f];fun_prop) 1
    (ae_of_all _ fun y => by dsimp [f]; rw [Complex.norm_exp_ofReal_mul_I])
  have eq : (∫ y, f y ∂γ) = (Real.exp (-a^2/2) : ℂ) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) a
    rw [charFun_apply_real] at h
    simpa [f, Complex.ofReal_exp, neg_div] using h
  have re := integral_re fi
  have im := integral_im fi
  rw [eq] at re im
  constructor
  · convert re using 1
    apply integral_congr_ae
    filter_upwards with x
    exact (Complex.exp_ofReal_mul_I_re (a*x)).symm
  · convert im using 1
    apply integral_congr_ae
    filter_upwards with x
    exact (Complex.exp_ofReal_mul_I_im (a*x)).symm

private theorem cos_int (a : ℝ) : Integrable (fun y => Real.cos (a*y)) γ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private theorem second_moments (k : ℝ) :
    (∫ y, Real.sin (k*y)^2 ∂γ) = (1-Real.exp (-2*k^2))/2 ∧
    (∫ y, Real.cos (k*y)^2 ∂γ) = (1+Real.exp (-2*k^2))/2 := by
  have ch := (characteristic (2*k)).1
  rw [show -(2*k)^2/2 = -2*k^2 by ring] at ch
  have cs (y : ℝ) : Real.cos (k*y)^2=(1+Real.cos ((2*k)*y))/2 := by
    rw [Real.cos_sq, mul_assoc];ring
  have ss (y : ℝ) : Real.sin (k*y)^2=(1-Real.cos ((2*k)*y))/2 := by
    rw [Real.sin_sq,cs];ring
  constructor
  · simp_rw [ss]
    rw [integral_div, integral_sub (integrable_const _) (cos_int _),ch]
    simp
  · simp_rw [cs]
    rw [integral_div, integral_add (integrable_const _) (cos_int _),ch]
    simp

private theorem marginal_eq (k : ℝ) :
    marginal k = fun x => (x^2 - cgf (score k) γ x) - Real.log (Real.sqrt (2*π)) := by
  funext x
  let Z := Real.sqrt (2*π)
  have hz : 0<Z := Real.sqrt_pos.mpr (by positivity)
  have hm : 0 < mgf (score k) γ x := mgf_pos (show x ∈ integrableExpSet (score k) γ by rw [full_exp];trivial)
  have ident : mgf (score k) γ x =
      (Z⁻¹ * Real.exp (x^2)) * ∫ y, Real.exp (-U k x y) := by
    rw [mgf,integral_gaussianReal_eq_integral_smul (v:=1) one_ne_zero, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,score,U]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have rearr : (∫ y, Real.exp (-U k x y)) = (Z * Real.exp (-(x^2))) * mgf (score k) γ x := by
    rw [ident,Real.exp_neg]
    field_simp
  rw [marginal,rearr,Real.log_mul (mul_pos hz (Real.exp_pos _)).ne' hm.ne',
    Real.log_mul hz.ne' (Real.exp_pos _).ne',Real.log_exp,cgf]
  dsimp [Z]
  ring

private theorem cgf_second (k : ℝ) :
    iteratedDeriv 2 (cgf (score k) γ) 0 = (1-Real.exp (-2*k^2))/2 := by
  have hi : (0:ℝ) ∈ interior (integrableExpSet (score k) γ) := by simp [full_exp]
  rw [iteratedDeriv_two_cgf hi,deriv_cgf_zero hi]
  simp [score, integral_neg, (characteristic k).2, (second_moments k).1]

theorem marginal_second (k : ℝ) :
    iteratedDeriv 2 (marginal k) 0 = 2-(1-Real.exp (-2*k^2))/2 := by
  rw [marginal_eq]
  have hc (n : ℕ) : ContDiffAt ℝ n (cgf (score k) γ) 0 :=
    (analyticAt_cgf (by simp [full_exp])).contDiffAt
  rw [iteratedDeriv_fun_sub ((by fun_prop : ContDiffAt ℝ 2 (fun x : ℝ => x^2) 0).sub (hc 2))
    (by fun_prop),iteratedDeriv_fun_sub (by fun_prop) (hc 2),cgf_second]
  norm_num [iteratedDeriv_fun_pow_zero,iteratedDeriv_succ,iteratedDeriv_one]

private theorem Ux (k y : ℝ) :
    deriv (fun x => U k x y) = fun x => Real.sin (k*y)+2*x := by
  funext x
  have h := ((((hasDerivAt_id x).mul_const (Real.sin (k*y))).const_add (y^2/2)).add
    ((hasDerivAt_id x).pow 2)).deriv
  convert h using 1 <;> simp [U]

private theorem Uy (k x : ℝ) :
    deriv (U k x) = fun y => y+x*k*Real.cos (k*y) := by
  funext y
  have h := ((((hasDerivAt_id y).pow 2).div_const 2).add
    (((Real.hasDerivAt_sin (k*y)).comp y ((hasDerivAt_id y).const_mul k)).const_mul x))
  have h' := (h.add_const (x^2)).deriv
  convert h' using 1 <;> first | rfl | (simp;ring)

theorem hidden_hessian (k x y : ℝ) :
    iteratedDeriv 2 (U k x) y = 1-x*k^2*Real.sin (k*y) := by
  rw [show (2:ℕ)=1+1 by rfl, iteratedDeriv_succ,iteratedDeriv_one,Uy]
  have h := (hasDerivAt_id y).add (((Real.hasDerivAt_cos (k*y)).comp y
    ((hasDerivAt_id y).const_mul k)).const_mul (x*k))
  convert h.deriv using 1 <;> first | rfl | (simp;ring)

theorem hidden_strongly_convex {k x : ℝ} (hk : 1 ≤ k) (hx : |x|<1/(2*k^2)) (y : ℝ) :
    1/2 ≤ iteratedDeriv 2 (U k x) y := by
  rw [hidden_hessian]
  have h1 := (lt_div_iff₀ (by positivity : 0<2*k^2)).mp hx
  have hu : x*k^2*Real.sin (k*y) ≤ |x| * k^2 := calc
    _ ≤ |x*k^2*Real.sin (k*y)| := le_abs_self _
    _ ≤ |x| * k^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  nlinarith

private theorem schur_zero (k y : ℝ) : schur k 0 y = 2-k^2*Real.cos (k*y)^2 := by
  have dxy : deriv (fun z => deriv (fun a => U k a z) 0) y = k*Real.cos (k*y) := by
    simp_rw [Ux, mul_zero,add_zero]
    have h := ((Real.hasDerivAt_sin (k*y)).comp y ((hasDerivAt_id y).const_mul k)).deriv
    convert h using 1 <;> first | rfl | (simp;ring)
  unfold schur
  rw [dxy,hidden_hessian, show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,Ux]
  rw [show deriv (fun x : ℝ => Real.sin (k*y)+2*x) 0 = 2 by simp]
  ring

theorem averaged_schur (k : ℝ) :
    (∫ y, schur k 0 y ∂γ) = 2-k^2/2*(1+Real.exp (-2*k^2)) := by
  simp_rw [schur_zero]
  have fi : Integrable (fun y => Real.cos (k*y)^2) γ := Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k*y),sq_nonneg (Real.sin (k*y))])
  rw [integral_sub (integrable_const _) (fi.const_mul _),integral_const_mul,(second_moments k).2]
  simp
  ring

/-- The true marginalized curvature stays above 3/2 while the mean pointwise
Schur complement can fall below any preassigned real bound. -/
theorem arbitrary_underestimate (B : ℝ) :
    ∃ k ≥ (1 : ℝ), 3/2 < iteratedDeriv 2 (marginal k) 0 ∧
      (∫ y, schur k 0 y ∂γ) < B := by
  let k := |B|+4
  have hp := Real.exp_pos (-2*k^2)
  refine ⟨k,by dsimp [k];linarith [abs_nonneg B],?_,?_⟩
  · rw [marginal_second];linarith
  · rw [averaged_schur]
    have h := mul_nonneg (sq_nonneg k) hp.le
    dsimp [k] at *
    nlinarith [abs_nonneg B,neg_abs_le B,sq_nonneg (|B|)]

end MarginalSchurExample
