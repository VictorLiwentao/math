module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace CantorMagnitudeOscillation
open Filter
open scoped Topology
/-- The gap contribution at dimensionless scale x, equal to tanh x. -/
def gap (x : ℝ) := (1 - Real.exp (-2*x)) / (1 + Real.exp (-2*x))
def term (x : ℝ) (n : ℕ) := 2^n * gap (x / (10000:ℝ)^n)
/-- The Cantor magnitude series at physical scale t = 2x/(1 - 2/10000). -/
def F (x : ℝ) := 1 + ∑' n : ℕ, term x n

private theorem gap_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap x ∧ gap x ≤ 1 ∧ gap x ≤ 2*x := by
  have he := Real.exp_pos (-2*x)
  have he1 := Real.exp_le_one_iff.mpr (show -2*x ≤ 0 by linarith)
  have hl := Real.add_one_le_exp (-2*x)
  have den : 0 < 1 + Real.exp (-2*x) := by linarith
  unfold gap
  refine ⟨div_nonneg (by linarith) den.le, (div_le_iff₀ den).mpr (by linarith), (div_le_iff₀ den).mpr ?_⟩
  nlinarith [mul_nonneg hx he.le]

private theorem gap_lower {x c : ℝ} (_hx : 0 ≤ x) (_hc : 0 ≤ c) (h : 1+c ≤ (1-c)*(1+2*x)) (h1 : c ≤ 1) :
    c ≤ gap x := by
  have he := Real.exp_pos (2*x)
  have hl := Real.add_one_le_exp (2*x)
  have hh := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1)
  have eq : gap x = (Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
    unfold gap; rw [show -2*x = -(2*x) by ring,Real.exp_neg]
    field_simp
  rw [eq,le_div_iff₀ (show 0 < Real.exp (2*x)+1 by linarith)]
  linarith

private theorem term_bounds {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ term x n ∧ term x n ≤ 2*x*((2:ℝ)/10000)^n := by
  have p : (0:ℝ) < 10000^n := pow_pos (by norm_num) n
  have b := gap_bounds (div_nonneg hx p.le)
  have p2 : (0:ℝ) ≤ 2^n := pow_nonneg (by norm_num) n
  refine ⟨mul_nonneg p2 b.1, (mul_le_mul_of_nonneg_left b.2.2 p2).trans_eq ?_⟩
  rw [div_pow];ring
private theorem geom : Summable (fun n:ℕ => ((2:ℝ)/10000)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)
theorem summable_terms {x : ℝ} (hx : 0 ≤ x) : Summable (term x) :=
  Summable.of_nonneg_of_le (fun n => (term_bounds hx n).1) (fun n => (term_bounds hx n).2) (geom.mul_left (2*x))

private theorem tail_identity (x:ℝ) (n:ℕ):term (10000*x) (n+1) = 2*term x n := by
  unfold term
  rw [pow_succ, pow_succ]
  have eq : (10000*x)/((10000:ℝ)^n*10000) = x/(10000:ℝ)^n := by field_simp
  rw [eq];ring

theorem scale_identity {x:ℝ} (hx : 0 ≤ x) : F (10000*x) = 2*F x - 1 + gap (10000*x) := by
  have ht := summable_terms (mul_nonneg (by norm_num : (0:ℝ)≤10000) hx)
  unfold F
  rw [ht.tsum_eq_zero_add]
  simp_rw [tail_identity]
  rw [tsum_mul_left]
  simp only [term,pow_zero,div_one,one_mul]
  ring

private theorem F_pos {x:ℝ} (h:0≤x) : 0<F x := by
  have hn : 0 ≤ ∑' n, term x n := tsum_nonneg (fun n => (term_bounds h n).1)
  unfold F; linarith

private theorem first_lower : (3:ℝ)/2 ≤ F 1 := by
  have h := gap_lower (x:=1) (c:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold F; rw [(summable_terms (show (0:ℝ)≤1 by norm_num)).tsum_eq_zero_add]
  have hn : 0 ≤ ∑' n : ℕ, term 1 (n+1) := tsum_nonneg (fun n => (term_bounds (by norm_num : (0:ℝ)≤1) (n+1)).1)
  have ht : term 1 0 = gap 1 := by simp [term]
  rw [ht]
  linarith

private theorem first_upper : F 100 ≤ (205:ℝ)/100 := by
  have hs := summable_terms (show (0:ℝ) ≤ 100 by norm_num)
  have htail : (∑' n : ℕ, term 100 (n+1)) ≤ ∑' n : ℕ, (200*((2:ℝ)/10000))*((2:ℝ)/10000)^n := by
    apply ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum _ (geom.mul_left _)
    intro n
    convert (term_bounds (by norm_num : (0:ℝ) ≤ 100) (n+1)).2 using 1
    rw [pow_succ]; ring
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/10000) (by norm_num)] at htail
  unfold F; rw [hs.tsum_eq_zero_add]
  have hg := (gap_bounds (by norm_num : (0:ℝ) ≤ 100)).2.1
  simp only [term,pow_zero,div_one,one_mul] at *
  linarith

private theorem lower_sequence (n:ℕ) : (149:ℝ)/100*2^n + 1/100 ≤ F (10000^n) := by
  induction n with
  | zero => norm_num at *; linarith [first_lower]
  | succ n ih =>
    have p : (1:ℝ) ≤ 10000^n := one_le_pow₀ (by norm_num)
    have q : 0 ≤ (10000:ℝ)^n := by linarith
    have hg := gap_lower (x:=10000*10000^n) (c:=99/100) (by linarith)
      (by norm_num) (by nlinarith) (by norm_num)
    rw [pow_succ' (10000:ℝ),scale_identity q,pow_succ]
    linarith
private theorem upper_sequence (n:ℕ) : F (100*(10000:ℝ)^n) ≤ (205:ℝ)/100*2^n := by
  induction n with
  | zero => simpa using first_upper
  | succ n ih =>
    have p : 0 ≤ (10000:ℝ)^n := pow_nonneg (by norm_num) _
    have q : (0:ℝ) ≤ 100*10000^n := mul_nonneg (by norm_num) p
    have hg := (gap_bounds (mul_nonneg (by norm_num : (0:ℝ)≤10000) q)).2.1
    rw [pow_succ' (10000:ℝ),show 100*(10000*(10000:ℝ)^n)=10000*(100*10000^n) by ring,scale_identity q,pow_succ]
    linarith

/-- Quantitatively separated values of F(100x)/F(x) at two interlaced scale sequences. -/
theorem separated_ratios (n:ℕ) :
    F (100*10000^n) / F (10000^n) ≤ 139/100 ∧
    143/100 ≤ F (100*(100*10000^n)) / F (100*10000^n) := by
  have p : (0:ℝ)<(10000:ℝ)^n := pow_pos (by norm_num) n
  have q : (0:ℝ)≤(2:ℝ)^n := pow_nonneg (by norm_num) n
  have h₁ := lower_sequence n
  have h₂ := upper_sequence n
  have h₃ := lower_sequence (n+1)
  rw [pow_succ' (10000:ℝ),pow_succ' (2:ℝ)] at h₃
  constructor
  · apply (div_le_iff₀ (F_pos p.le)).mpr; linarith
  · apply (le_div_iff₀ (F_pos (mul_nonneg (by norm_num) p.le))).mpr
    rw [show 100*(100*(10000:ℝ)^n) = 10000*10000^n by ring]
    linarith

/-- The relative magnitude ratio has no finite limit as the scale tends to infinity. -/
theorem no_ratio_limit : ¬ ∃ a:ℝ, Tendsto (fun x:ℝ => F (100*x)/F x) atTop (𝓝 a) := by
  rintro ⟨a,ha⟩
  have ht : Tendsto (fun n:ℕ => (10000:ℝ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hu : Tendsto (fun n:ℕ => 100*(10000:ℝ)^n) atTop atTop := ht.const_mul_atTop (by norm_num)
  have h₁ : a ≤ 139/100 := le_of_tendsto (ha.comp ht) (.of_forall fun n => (separated_ratios n).1)
  have h₂ : 143/100 ≤ a := ge_of_tendsto (ha.comp hu) (.of_forall fun n => (separated_ratios n).2)
  linarith
end CantorMagnitudeOscillation
