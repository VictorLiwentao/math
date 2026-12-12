module
public import SolvedProblems.WitsenhausenSignCount

/-! Exact nonnegativity for rational polynomials on closed rational intervals.
No squarefreeness or endpoint hypotheses are required. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial

open Set

def outsideL (p : Uni) (l : ℚ) := sample p (fun i => l-(i+1:ℕ))
def outsideR (p : Uni) (r : ℚ) := sample p (fun i => r+(i+1:ℕ))

def critical (p f : Uni) (l r : ℚ) : Bool :=
  decide ((headInfo p).2 = 0) ||
    decide (negativeSum p f (gate l r) (outsideL p l) (outsideR p r) = 0)

theorem critical_iff (p f : Uni) {l r : ℚ} (h : l ≤ r) :
    critical p f l r = true ↔
      (poly p ≠ 0 → ∀ x ∈ Ioo (l:ℝ) (r:ℝ), (poly p).eval x = 0 → 0 ≤ (poly f).eval x) := by
  by_cases hp : poly p = 0
  · simp [critical,head_zero,hp]
  have hl : (poly p).eval (outsideL p l:ℝ) ≠ 0 := by
    apply sample_ne hp
    intro i j he
    simp at he
    exact he
  have hr : (poly p).eval (outsideR p r:ℝ) ≠ 0 := by
    apply sample_ne hp
    intro i j he
    simp at he
    exact he
  have ha : outsideL p l < l := by unfold outsideL sample; exact sub_lt_self _ (by positivity)
  have hb : r < outsideR p r := by unfold outsideR sample; exact lt_add_of_pos_right _ (by positivity)
  have hab := (ha.trans_le h).trans hb
  simp only [critical,head_zero,hp,decide_false,Bool.false_or,decide_eq_true_eq,ne_eq,
    not_false_eq_true,true_implies,negativeSum_eq _ _ _ hab hl hr,gate_pos h]
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)]
  constructor
  · intro all x hx he
    have hh := all x (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he),
      (show (outsideL p l:ℝ) < l by exact_mod_cast ha).trans hx.1,
      hx.2.trans (by exact_mod_cast hb)⟩)
    by_contra! hn
    rw [ite_eq_left ⟨hn,hx.1,hx.2⟩] at hh
    norm_num at hh
  intro all x hx
  apply ite_eq_right
  rintro ⟨hn,hx'⟩
  exact hn.not_ge (all x hx' ((mem_roots hp).mp (Multiset.mem_toFinset.mp
    (Finset.mem_filter.mp hx).1)))

theorem min_test (p : ℝ[X]) {l r : ℝ} (hlr : l ≤ r) (hl : 0 ≤ p.eval l) (hr : 0 ≤ p.eval r)
    (h : p.derivative ≠ 0 → ∀ x ∈ Ioo l r, p.derivative.eval x = 0 → 0 ≤ p.eval x) :
    ∀ x ∈ Icc l r, 0 ≤ p.eval x := by
  by_cases hd : p.derivative = 0
  · have e := eq_C_of_derivative_eq_zero hd
    rw [e,eval_C] at hl
    intro x _
    rwa [e,eval_C]
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr)
    p.continuous.continuousOn
  intro t ht
  apply le_trans _ (hmin ht)
  rcases hx.1.eq_or_lt with he|h₁
  · rwa [←he]
  rcases hx.2.eq_or_lt with he|h₂
  · rwa [he]
  have hz := (hmin.isLocalMin (Icc_mem_nhds h₁ h₂)).deriv_eq_zero
  exact h hd x ⟨h₁,h₂⟩ (by rwa [←Polynomial.deriv])

def nonnegQ (p : Uni) (l r : ℚ) : Bool :=
  decide (r < l) || (decide (0 ≤ plug l p) && decide (0 ≤ plug r p) && critical (diff p) p l r)

theorem nonnegQ_iff (p : Uni) (l r : ℚ) :
    nonnegQ p l r = true ↔ ∀ x ∈ Icc (l:ℝ) (r:ℝ), 0 ≤ val real x p := by
  rcases lt_or_ge r l with h|h
  · have h' : (r:ℝ) < l := by exact_mod_cast h
    simp [nonnegQ,h]
  have h' : (l:ℝ) ≤ r := by exact_mod_cast h
  have he (x : ℚ) : 0 ≤ plug x p ↔ 0 ≤ (poly p).eval (x:ℝ) := by
    rw [←eval_cast]
    norm_cast
  simp only [nonnegQ,h.not_gt,decide_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    critical_iff _ _ h,poly_diff,he,←eval_poly]
  exact ⟨fun hh => min_test _ h' hh.1.1 hh.1.2 hh.2,
    fun hh => ⟨⟨hh _ (left_mem_Icc.mpr h'),hh _ (right_mem_Icc.mpr h')⟩,
      fun _ x hx _ => hh x (Ioo_subset_Icc_self hx)⟩⟩

end Witsenhausen.Score.Exact
