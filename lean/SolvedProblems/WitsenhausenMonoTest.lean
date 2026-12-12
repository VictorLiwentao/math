module
public import SolvedProblems.WitsenhausenSignDecision

/-! Monotonicity on each piece and the exact jump comparisons at cuts. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial

namespace Pieces
open Set Filter Topology

theorem Ordered.tip {p : Pieces} {l r : ℝ} (h : p.Ordered l r) : ContinuousAt p.read r := by
  induction p generalizing l r with
  | leaf q => exact (cont real q).continuousAt
  | branch c a b _ ih =>
    rw [Ordered] at h
    apply (ih h.2).congr
    filter_upwards [Ioi_mem_nhds h.2.lt] with t ht
    simp [read,(show (c:ℝ) < t from ht).not_gt]

theorem extend {Y : Type} [TopologicalSpace Y] {l r : ℝ} (h : l < r) {f : ℝ → Y} (hc : ContinuousAt f r)
    {s : Set Y} (hs : IsClosed s) (hh : ∀ x ∈ Ico l r, f x ∈ s) : f r ∈ s := by
  have hm : r ∈ closure (Ico l r) := by rw [closure_Ico h.ne]; exact right_mem_Icc.mpr h.le
  exact closure_minimal (image_subset_iff.mpr hh) hs (hc.continuousWithinAt.mem_closure_image hm)

theorem increasing (p : Uni) {l r : ℚ} (h : (l:ℝ) < r) :
    nonnegQ (diff p) l r = true ↔ MonotoneOn (fun x => val real x p) (Icc (l:ℝ) r) := by
  rw [nonnegQ_iff]
  constructor
  · intro he
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont real p).continuousOn
      (fun x _ => (hasDeriv real p x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hasDeriv real p x).deriv]
    exact he x (interior_subset hx)
  intro hm x hx
  have sub : Ioo (l:ℝ) r ⊆ {t | 0 ≤ val real t (diff p)} := by
    intro y hy
    have h' := hm.derivWithin_nonneg (x := y)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2),(hasDeriv real p y).deriv] at h'
    exact h'
  exact closure_minimal sub (isClosed_le continuous_const (cont real (diff p)))
    (by rwa [closure_Ioo h.ne])

theorem split_mono {a b : Pieces} {c : ℚ} {l r : ℝ}
    (ha : a.Ordered l c) (hb : b.Ordered c r) :
    MonotoneOn (branch c a b).read (Icc l r) ↔
    MonotoneOn a.read (Icc l c) ∧ MonotoneOn b.read (Icc c r) ∧ a.read c ≤ b.read c := by
  constructor
  · intro h
    have left (x : ℝ) (hx : x ∈ Ico l c) : a.read x ≤ b.read c := by
      have he := h (show x ∈ Icc l r from ⟨hx.1,hx.2.le.trans hb.lt.le⟩)
        (show (c:ℝ) ∈ Icc l r from ⟨ha.lt.le,hb.lt.le⟩) hx.2.le
      simpa [read,hx.2] using he
    refine ⟨?_,?_,extend ha.lt ha.tip (s := Iic (b.read c)) isClosed_Iic left⟩
    · intro x hx y hy hxy
      have pair (t : ℝ) (ht : t ∈ Ico x c) : a.read x ≤ a.read t := by
        have he := h (show x ∈ Icc l r from ⟨hx.1,hx.2.trans hb.lt.le⟩)
          (show t ∈ Icc l r from ⟨hx.1.trans ht.1,ht.2.le.trans hb.lt.le⟩) ht.1
        simpa [read,ht.2,ht.1.trans_lt ht.2] using he
      rcases hy.2.eq_or_lt with e|e
      · subst y
        rcases hxy.eq_or_lt with rfl|hxc
        · exact le_rfl
        exact extend hxc ha.tip (s := Ici (a.read x)) isClosed_Ici pair
      exact pair y ⟨hxy,e⟩
    intro x hx y hy hxy
    have he := h (show x ∈ Icc l r from ⟨ha.lt.le.trans hx.1,hx.2⟩)
      (show y ∈ Icc l r from ⟨ha.lt.le.trans hy.1,hy.2⟩) hxy
    simpa [read,hx.1.not_gt,hy.1.not_gt] using he
  rintro ⟨h₁,h₂,h₃⟩ x hx y hy hxy
  simp only [read]
  by_cases e : y < (c:ℝ)
  · rw [ite_eq_left e,ite_eq_left (hxy.trans_lt e)]
    exact h₁ ⟨hx.1,(hxy.trans_lt e).le⟩ ⟨hy.1,e.le⟩ hxy
  rw [ite_eq_right e]
  by_cases d : x < (c:ℝ)
  · rw [ite_eq_left d]
    exact (h₁ ⟨hx.1,d.le⟩ ⟨ha.lt.le,le_rfl⟩ d.le).trans (h₃.trans
      (h₂ ⟨le_rfl,hb.lt.le⟩ ⟨le_of_not_gt e,hy.2⟩ (le_of_not_gt e)))
  rw [ite_eq_right d]
  exact h₂ ⟨le_of_not_gt d,hx.2⟩ ⟨le_of_not_gt e,hy.2⟩ hxy

def monoQ : Pieces → ℚ → ℚ → Bool
  | leaf p, l, r => nonnegQ (diff p) l r
  | branch c a b, l, r =>
    monoQ a l c && (monoQ b c r && decide (a.run c ≤ b.run c))

theorem monoQ_iff {p : Pieces} {l r : ℚ} (h : p.Ordered l r) :
    p.monoQ l r = true ↔ MonotoneOn p.read (Icc (l:ℝ) r) := by
  induction p generalizing l r with
  | leaf q => exact increasing q h.lt
  | branch c a b ih jh =>
    rw [Ordered] at h
    rw [monoQ,Bool.and_eq_true,Bool.and_eq_true,ih h.1,jh h.2,decide_eq_true_eq,
      split_mono h.1 h.2,←run_eq,←run_eq]
    norm_cast

end Pieces

end Witsenhausen.Score.Exact
