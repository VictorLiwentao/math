module
public import SolvedProblems.WitsenhausenRoundedAction

/-! A cost bound after perturbing an arbitrary bounded encoder and reoptimizing its decoder. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {B n : ℕ} {lam σ : ℝ} {a b : ℝ → ℝ}

theorem risk_transfer (box : ParameterBox lam σ B) {ε : ℝ} (he : 0 < ε)
    (hd : (∫ s, (encode (radius B n) b s - encode (radius B n) a s)^2 ∂normal) ≤ ε^2) :
    risk lam σ B n b ≤ risk lam σ B n a + 80*(radius B n)^2*ε := by
  let R := radius B n
  let f := encode R a
  let y := encode R b
  let g := bayes f
  let d := y - f
  let E := fun s => allowance R ε s (d s)
  obtain ⟨hr,hb⟩ := radius_large box (radius_bounds box n).1
  have hr' : 0 ≤ R := by unfold R; linarith
  have hf : Measurable f := (encode_mono _ _).measurable
  have hy : Measurable y := (encode_mono _ _).measurable
  have hg : Measurable g := measurable_bayes hf
  have hG (z : ℝ) : |g z| ≤ R := by
    rw [show g z = first f z / mass f z from rfl,abs_div,abs_of_pos (mass_pos hf z),
      div_le_iff₀ (mass_pos hf z)]
    exact first_bound hr' a z
  have hE : Measurable E := by unfold E allowance d; simp only [Pi.sub_apply]; fun_prop
  have hp : MemLp d 2 normal := (encode_Lp hr' b).sub (encode_Lp hr' a)
  have ha := (best_decoder lam σ hy hg).trans
    ((action_cost box.lam_pos σ hy g).le.trans (lintegral_mono (μ := normal)
      (fun s => action_change box hr hb hg hG (abs_le.mpr (encode_mem hr' a s))
        (abs_le.mpr (encode_mem hr' b s)) he s)))
  change reduced lam σ y ≤ ∫⁻ s, action lam σ g s (f s) + ENNReal.ofReal (E s) ∂normal at ha
  rw [lintegral_add_right _ (show Measurable (fun s => ENNReal.ofReal (E s)) from ENNReal.measurable_ofReal.comp hE),
    ← action_cost box.lam_pos σ hf g,
    ← ofReal_integral_eq_lintegral_ofReal (allowance_int hp R ε)
      (ae_of_all _ (fun s => allowance_nonneg R he s (d s)))] at ha
  have hf' : cost lam σ f g ≠ ⊤ := encoder_finite lam σ R hr' a
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf',ENNReal.ofReal_ne_top⟩) ha
  rw [ENNReal.toReal_add hf' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg (fun s => allowance_nonneg R he s (d s)))] at hu
  exact hu.trans (add_le_add le_rfl (allowance_mean hp R he hd))

theorem perturbation_budget (B n : ℕ) :
    80*(radius B n)^2*tau B n^56 ≤ tau B n^50 := by
  have hp := tau_pos B n
  have hr : 0 ≤ radius B n := by unfold radius; positivity
  have h : 80*(radius B n*tau B n)^2 * tau B n^4 ≤ 1 := by
    apply le_trans (b := 80*1^2*(1/4:ℝ)^4)
    · gcongr
      · exact radius_scale B n
      exact tau_small B n
    norm_num
  calc
    _ = (80*(radius B n*tau B n)^2 * tau B n^4) * tau B n^50 := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h

theorem rounded_cost (box : ParameterBox lam σ B) (r : Inputs lam σ B)
    (ha : risk lam σ B n a ≤ (value lam σ).toReal + 4*tau B n^16)
    (hb : Relaxed B n b) {p : ℕ} (hp : p ≤ (n+1)^2)
    (hd : (∫ s, (encode (radius B n) b s - encode (radius B n) a s)^2 ∂normal)
      ≤ (tau B n^56)^2) :
    cost lam σ (encode (radius B n) b) (finiteDecoder B n (r.c n) b) ≤
      value lam σ + ENNReal.ofReal ((1/2:ℝ)^p) := by
  have hr : 0 ≤ radius B n := by unfold radius; positivity
  have he := risk_transfer box (pow_pos (tau_pos B n) 56) hd
  have hv : 6*tau B n^16 ≤ (1/2:ℝ)^p := by
    have h₁ : p ≤ height B n^2 := hp.trans (Nat.pow_le_pow_left (by unfold height; omega) 2)
    have ht : tau B n ≤ (1/2:ℝ)^p := by
      rw [tau_eq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h₁
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_pos B n).le
      (tau_small B n) 2) (tau_pos B n).le
    linarith [tau_pow B n (show 3 ≤ 16 by decide),tau_pos B n]
  apply (decoder_cost_relaxed box hb (r.hc n)).trans
  rw [← ENNReal.ofReal_toReal (encoder_finite lam σ _ hr b),
    ← ENNReal.ofReal_toReal (value_finite lam σ),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (pow_nonneg (tau_pos B n).le _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change risk lam σ B n b + _ ≤ _
  linarith only [ha,he,hv,perturbation_budget B n,tau_pow B n (show 16 ≤ 50 by decide),
    tau_pow B n (show 16 ≤ 58 by decide)]

end Witsenhausen.Score.Search
