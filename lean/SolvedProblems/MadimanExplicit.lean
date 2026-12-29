module

public import SolvedProblems.MadimanAllExponents

/-! The explicit widths and scales in the paper. The lower bounds use
finite positive tests only, even for the signed magnitude functional. -/
@[expose] public section
noncomputable section
namespace RectangleMagnitude
open Real Set FirstMagnitude
set_option autoImplicit false

/-- Both rational comparisons hold for each rectangle separately. -/
theorem euclidean_min :
    midpoints (rect wide narrow) (rect narrow wide) = rect 1 1 ∧
    ∀ F ∈ ({magnitude,maximumDiversity} : Set (Set ℂ → ℝ → ℝ)),
      F (rect 1 1) scale ≤ 48000/47905 ∧ (48000:ℝ)/47905 < 100199/100000 ∧
      100199/100000 ≤ min (F (rect wide narrow) scale) (F (rect narrow wide) scale) := by
  refine ⟨euclidean_counterexample.1,fun F hF ↦
    ⟨(euclidean_counterexample.2 F hF).1,by norm_num,?_⟩⟩
  have h₁ := corner_lower (Or.inl ⟨rfl,rfl⟩)
  have h₂ := corner_lower (Or.inr ⟨rfl,rfl⟩)
  rcases hF with rfl|h
  · exact le_min
      (h₁.trans (diversity_le (t:=scale) (expanded_energy (a:=wide) (b:=narrow) (by norm_num [wide]) (by norm_num [narrow])) (by norm_num [scale])))
      (h₂.trans (diversity_le (t:=scale) (expanded_energy (a:=narrow) (b:=wide) (by norm_num [narrow]) (by norm_num [wide])) (by norm_num [scale])))
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact le_min h₁ h₂

/-- Compare the exponential upper bound to the two endpoints of a long axis. -/
theorem axis_margin {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    let t := b / 1000
    let a := 2 - b / 100
    let M := 2 - b / 48
    exp (t*M) < 2/(1+exp (-(t*(2*a)))) := by
  let t := b / 1000
  let a := 2 - b / 100
  let M := 2 - b / 48
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := by unfold a; linarith
  have hM : 0 < M := by unfold M; linarith
  have small : t*(2*a*M) < a-M := by
    have k := mul_le_mul (show a ≤ 2 by unfold a; linarith) (show M ≤ 2 by unfold M; linarith)
      hM.le (by norm_num : (0:ℝ) ≤ 2)
    have c := mul_le_mul_of_nonneg_left k ht.le
    change t*(2*a*M) < (2-b/100)-(2-b/48)
    dsimp only [t] at *
    linarith only [c,hb]
  have denom : 0 < 1+t*(2*a) := by positivity
  have rational : (1+1/(1+t*(2*a)))/2 < 1-t*M := by
    field_simp [denom.ne']
    nlinarith only [mul_lt_mul_of_pos_right small ht]
  have ke : exp (-(t*(2*a))) ≤ 1/(1+t*(2*a)) := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le denom
    linarith only [add_one_le_exp (t*(2*a))]
  have sep : (1+exp (-(t*(2*a))))/2 < exp (-(t*M)) := by
    linarith only [ke,rational,add_one_le_exp (-(t*M))]
  rw [exp_neg (t*M),inv_eq_one_div,lt_div_iff₀ (exp_pos _)] at sep
  change exp (t*M) < 2/(1+exp (-(t*(2*a))))
  rw [lt_div_iff₀ (by positivity)]
  linarith only [sep]

/-- Theorem B for the specified ℓp planes, using the printed parameters. -/
theorem explicit_lp {p : ℝ} (hp : 1 < p) (hp' : p ≤ 2) :
    let e := (p-1)/100
    let t := (p-1)/1000
    0 < e ∧ e < 1 ∧ 0 < t ∧ midpoints (rect (2-e) e) (rect e (2-e)) = rect 1 1 ∧
    ∀ F ∈ ({lpMagnitude p,lpMaximumDiversity p} : Set (Set ℂ → ℝ → ℝ)),
      F (rect 1 1) t < min (F (rect (2-e) e) t) (F (rect e (2-e)) t) := by
  let e := (p-1)/100
  let t := (p-1)/1000
  have he : 0 < e := by unfold e; linarith
  have he' : e < 1 := by unfold e; linarith
  have ht : 0 < t := by unfold t; linarith
  have ha : 0 ≤ 2-e := by linarith
  have sqB : pEnergyBound p (rect 1 1) (2-(p-1)/48) := by
    intro n x a hx
    exact lp_gap hp hp' x a hx
  have v (b : Bool) : pQuantity b p (rect 1 1) t <
      min (pQuantity b p (rect (2-e) e) t) (pQuantity b p (rect e (2-e)) t) := by
    have up := csSup_le (s:=pRatios b p (rect 1 1) t) ⟨0,Or.inl rfl⟩ (p_upper b sqB ht.le)
    have ⟨l,r⟩ := rectangle_axis hp hp' ha (by linarith) he.le (by linarith) ht.le b
    exact up.trans_lt ((axis_margin (sub_pos.mpr hp) (by linarith)).trans_le (le_min l r))
  refine ⟨he,he',ht,midpoint_rect ha he.le (by ring),?_⟩
  rintro F (rfl|h)
  · exact v false
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact v true

end RectangleMagnitude
