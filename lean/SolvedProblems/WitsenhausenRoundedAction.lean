module
public import SolvedProblems.WitsenhausenBoundedLoss

/-! Compare the cost of two bounded encoders using the same decoder, allowing the reference encoder to be suboptimal. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {lam σ B R : ℝ} {g : ℝ → ℝ}

noncomputable def allowance (R ε s d : ℝ) := 20*R^2*(ε + ε*s^2 + 2*d^2/ε)

theorem allowance_nonneg (R : ℝ) {ε : ℝ} (he : 0 < ε) (s d : ℝ) :
    0 ≤ allowance R ε s d := by unfold allowance; positivity

theorem young_bound (s d : ℝ) {ε : ℝ} (he : 0 < ε) :
    2*|s| * |d| ≤ ε*s^2 + d^2/ε := by
  rw [←sub_le_iff_le_add',le_div_iff₀ he]
  nlinarith [sq_nonneg (ε*|s|-|d|),sq_abs d,congrArg (fun t => ε^2*t) (sq_abs s)]

theorem action_change (box : ParameterBox lam σ B) (hr : 64 ≤ R) (hb : B ≤ R)
    (hg : Measurable g) (h : ∀ z, |g z| ≤ R)
    {x y ε : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (he : 0 < ε) (s : ℝ) :
    action lam σ g s y ≤ action lam σ g s x + ENNReal.ofReal (allowance R ε s (y-x)) := by
  have hp : 0 < R := by linarith
  have hl := box.lam_pos
  have hs := box.sigma
  have f := noise_finite_of_bound h
  have hn (t : ℝ) : action lam σ g s t ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,f t⟩
  apply (ENNReal.toReal_le_toReal (hn y)
    (ENNReal.add_ne_top.mpr ⟨hn x,ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (hn x) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (allowance_nonneg _ he _ _),action_real hl _ f,action_real hl _ f]
  have h₁ : lam*(y-σ*s)^2 - lam*(x-σ*s)^2 ≤ R*(2*R + 2*R*|s|)*|y-x| := by
    rw [show lam*(y-σ*s)^2 - lam*(x-σ*s)^2 = lam*((y+x) - 2*σ*s)*(y-x) by ring]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_pos hl]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul (box.lam_hi.trans hb) _ (abs_nonneg _) hp.le
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*σ)]
    exact add_le_add (by linarith [abs_add_le y x])
      (mul_le_mul_of_nonneg_right (by linarith [box.sigma_hi]) (abs_nonneg _))
  have h₂ := noise_lipschitz hr hg h hx hy
  have h₃ := young_bound 1 (y-x) he
  rw [abs_one,one_pow,mul_one] at h₃
  have h₄ := young_bound s (y-x) he
  have he' : 36*|y-x| + 2*|s| * |y-x| ≤ 20*(ε+ε*s^2+2*(y-x)^2/ε) := by
    rw [mul_div_assoc]
    linarith only [h₃,h₄,mul_nonneg he.le (sq_nonneg s),
      div_nonneg (sq_nonneg (y-x)) he.le,he]
  unfold allowance
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he' (sq_nonneg R)]

theorem allowance_int {d : ℝ → ℝ} (hd : MemLp d 2 normal) (R ε : ℝ) :
    Integrable (fun s => allowance R ε s (d s)) normal :=
  ((integrable_const ε |>.add ((ProbabilityTheory.memLp_id_gaussianReal' 2
    (by norm_num)).integrable_sq.const_mul ε)).add
      ((hd.integrable_sq.const_mul 2).div_const ε)).const_mul _

theorem allowance_mean {d : ℝ → ℝ} (hd : MemLp d 2 normal) (R : ℝ) {ε : ℝ}
    (he : 0 < ε) (h : (∫ s, (d s)^2 ∂normal) ≤ ε^2) :
    (∫ s, allowance R ε s (d s) ∂normal) ≤ 80*R^2*ε := by
  have hi : Integrable (fun s : ℝ => ε*s^2) normal :=
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.const_mul _
  have hj : Integrable (fun s : ℝ => 2*(d s)^2/ε) normal :=
    (hd.integrable_sq.const_mul _).div_const _
  have hk : Integrable (fun s : ℝ => ε + ε*s^2) normal := (integrable_const ε).add hi
  simp only [allowance]
  rw [integral_const_mul,integral_add hk hj,
    integral_add (integrable_const ε) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul,gaussian_second,integral_div,integral_const_mul]
  have hh : 2*(∫ s, (d s)^2 ∂normal)/ε ≤ 2*ε := by rw [div_le_iff₀ he]; linarith
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg R)]

end Witsenhausen.Score.Search
