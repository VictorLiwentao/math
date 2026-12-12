module
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! Real-variable proofs of the three sign facts needed for the
Sturm–Tarski argument. At a simple root the other factor evaluates
to the derivative and has constant sign. -/
public section
namespace Polynomial

theorem sign_eval_const (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases lt_or_gt_of_ne (hz a (Set.left_mem_Icc.mpr hab)) with ha|ha <;>
    rcases lt_or_gt_of_ne (hz b (Set.right_mem_Icc.mpr hab)) with hb|hb
  · rw [sign_neg ha,sign_neg hb]
  · obtain ⟨x,hx,hv⟩ := intermediate_value_Icc hab p.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (p.eval a) (p.eval b) from ⟨ha.le,hb.le⟩)
    exact (hz x hx hv).elim
  · obtain ⟨x,hx,hv⟩ := intermediate_value_Icc' hab p.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (p.eval b) (p.eval a) from ⟨hb.le,ha.le⟩)
    exact (hz x hx hv).elim
  rw [sign_pos ha,sign_pos hb]

theorem signs_at_nonroot (p : ℝ[X]) {a r b : ℝ} (har : a < r) (hrb : r < b)
    (hr : p.eval r ≠ 0) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval r) ∧
      SignType.sign (p.eval b) = SignType.sign (p.eval r) := by
  have h : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0 := by
    intro x hx
    by_cases he : x = r
    · exact he.symm ▸ hr
    exact hz x hx he
  exact ⟨p.sign_eval_const har.le fun x hx => h x ⟨hx.1,hx.2.trans hrb.le⟩,
    (p.sign_eval_const hrb.le fun x hx => h x ⟨har.le.trans hx.1,hx.2⟩).symm⟩

theorem signs_at_root (p : ℝ[X]) {a r b : ℝ} (har : a < r) (hrb : r < b)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = -SignType.sign (p.derivative.eval r) ∧
    SignType.sign (p.eval b) = SignType.sign (p.derivative.eval r) := by
  obtain ⟨q,rfl⟩ := (dvd_iff_isRoot (p := p) (a := r)).mpr hr
  have he : (derivative ((X-C r)*q)).eval r = q.eval r := by
    simp [derivative_mul]
  rw [he] at hd
  obtain ⟨ha,hb⟩ := q.signs_at_nonroot har hrb hd (fun x hx hxr hq =>
    hz x hx hxr (by rw [eval_mul,hq,mul_zero]))
  simp only [he,eval_mul,eval_sub,eval_X,eval_C,sign_mul,sign_neg (sub_neg.mpr har),
    sign_pos (sub_pos.mpr hrb),ha,hb,neg_one_mul,one_mul,and_self]

end Polynomial
