module
public import SolvedProblems.WitsenhausenStableLeaf

/-! Ordering, monotonicity and approximation off moved cuts for entire trees. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace Template
variable {B n m : ℕ} {lam σ l r u v : ℝ} {x y : Fin m → ℝ} {a b : Template m} {j : Fin m}

theorem splice_mono {f g : ℝ → ℝ} {c : ℝ}
    (ha : MonotoneOn f (Icc u c)) (hb : MonotoneOn g (Icc c v))
    (hc : f c ≤ g c) : MonotoneOn (splice f g c) (Icc u v) := by
  intro s hs t ht hst
  unfold splice
  by_cases h : s < c
  · rw [ite_eq_left h]
    split
    next e => exact ha ⟨hs.1,h.le⟩ ⟨hs.1.trans hst,e.le⟩ hst
    next e =>
      have h' := le_of_not_gt e
      exact (ha ⟨hs.1,h.le⟩ ⟨hs.1.trans h.le,le_rfl⟩ h.le).trans
        (hc.trans (hb ⟨le_rfl,h'.trans ht.2⟩ ⟨h',ht.2⟩ h'))
  have h' := le_of_not_gt h
  rw [ite_eq_right h,ite_eq_right (h'.trans hst).not_gt]
  exact hb ⟨h',hs.2⟩ ⟨h'.trans hst,ht.2⟩ hst

theorem Stable.combine (ha : Stable B n x y a l (x j) u (y j))
    (hb : Stable B n x y b (x j) r (y j) v)
    (h : eval B n x a (x j) + eta B n ≤ eval B n x b (x j))
    (hj : |x j-y j| ≤ xi B n)
    (hl : l < x j) (hr : x j ≤ r) (hu : u < y j) (hv : y j ≤ v) :
    Stable B n x y (.join j a b) l r u v := by
  refine ⟨⟨ha.ordered,hb.ordered⟩,?_,?_,?_,?_,?_⟩
  · rw [eval]
    apply splice_mono ha.mono hb.mono
    linarith only [h,(abs_le.mp ha.last).1,(abs_le.mp hb.first).2,slope_budget B n]
  · intro z hz
    rw [eval,splice]
    split
    next e => exact ha.bound z ⟨hz.1,e.le⟩
    next e => exact hb.bound z ⟨le_of_not_gt e,hz.2⟩
  · simpa only [eval,splice,ite_eq_left hl,ite_eq_left hu] using ha.first
  · simpa only [eval,splice,ite_eq_right hr.not_gt,ite_eq_right hv.not_gt] using hb.last
  intro z hz hz' he
  simp only [cuts,List.forall_mem_cons,List.forall_mem_append] at he
  obtain ⟨hc,ea,eb⟩ := he
  rw [eval,eval,splice,splice]
  rcases lt_or_ge z (x j) with e|e
  · rw [abs_of_neg (sub_neg.mpr e)] at hc
    have e' : z < y j := by linarith only [hc,(abs_le.mp hj).2]
    rw [ite_eq_left e,ite_eq_left e']
    exact ha.off z ⟨hz.1,e.le⟩ ⟨hz'.1,e'.le⟩ ea
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at hc
  have e' : y j ≤ z := by linarith only [hc,(abs_le.mp hj).1]
  rw [ite_eq_right e.not_gt,ite_eq_right e'.not_gt]
  exact hb.off z ⟨e,hz.2⟩ ⟨e',hz'.2⟩ eb

theorem stable (box : ParameterBox lam σ B) (hx : ∀ j, |x j| ≤ cap B n)
    (hy : ∀ j, |x j-y j| ≤ xi B n) (h : Margins B n x a l r)
    (hl : |l-u| ≤ xi B n) (hr : |r-v| ≤ xi B n)
    (hl' : -1 ≤ l) (hr' : r ≤ 1) (hu : -1 ≤ u) (hv : v ≤ 1) :
    Stable B n x y a l r u v := by
  induction a generalizing l r u v with
  | leaf i k f => exact stable_leaf box hx hy h hl hr hl' hr' hu hv
  | join j a b ha hb =>
    rw [Margins] at h
    have h₁ := width h.1
    have h₂ := width h.2.1
    have hn := xi_pos B n
    have he := width_budget box n
    have hd : l < x j := by linarith
    have hg : x j ≤ r := by linarith
    have hw : u < y j := by linarith [(abs_le.mp hl).1,(abs_le.mp (hy j)).2]
    have hz : y j ≤ v := by linarith [(abs_le.mp hr).2,(abs_le.mp (hy j)).1]
    exact (ha h.1 hl (hy j) hl' (hg.trans hr') hu (hz.trans hv)).combine
      (hb h.2.1 (hy j) hr (hl'.trans hd.le) hr' (hu.trans hw.le) hv)
      h.2.2 (hy j) hd hg hw hz

end Template

end Witsenhausen.Score.Search
