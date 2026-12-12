module
public import SolvedProblems.WitsenhausenTemplate

/-! Preservation of feasibility for the output controller on individual pieces. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace Template

variable {B n m i k : ℕ} {lam σ l r u v : ℝ} {x y : Fin m → ℝ}

def Ordered (y : Fin m → ℝ) : Template m → ℝ → ℝ → Prop
  | .leaf .., u, v => u < v
  | .join j a b, u, v => Ordered y a u (y j) ∧ Ordered y b (y j) v

theorem compile_ordered (hr : 0 < radius B n) {q : Fin m → ℚ} {a : Template m}
    (h : Ordered (fun j => q j) a u v) :
    (compile B n q a).Ordered (radius B n*u) (radius B n*v) := by
  induction a generalizing u v with
  | leaf i k f =>
    change radius B n*u < radius B n*v
    exact mul_lt_mul_of_pos_left h hr
  | join j a b ha hb =>
    rw [Ordered] at h
    rw [compile,Exact.Pieces.Ordered,Exact.cutQ_cast]
    exact ⟨ha h.1,hb h.2⟩

structure Stable (B n : ℕ) (x y : Fin m → ℝ) (a : Template m) (l r u v : ℝ) : Prop where
  ordered : Ordered y a u v
  mono : MonotoneOn (eval B n y a) (Icc u v)
  bound : ∀ z ∈ Icc u v, |eval B n y a z| ≤ K B n + 1
  first : |eval B n x a l - eval B n y a u| ≤ tau B n^128
  last : |eval B n x a r - eval B n y a v| ≤ tau B n^128
  off : ∀ z ∈ Icc l r, z ∈ Icc u v → (∀ c ∈ a.cuts x, xi B n < |z-c|) →
    |eval B n x a z - eval B n y a z| ≤ tau B n^128

theorem stable_leaf (box : ParameterBox lam σ B) (hx : ∀ j, |x j| ≤ cap B n)
    (hy : ∀ j, |x j-y j| ≤ xi B n) {f : ℕ → Fin m}
    (h : Margins B n x (.leaf i k f) l r)
    (hl : |l-u| ≤ xi B n) (hr : |r-v| ≤ xi B n)
    (hl' : -1 ≤ l) (hr' : r ≤ 1) (hu : -1 ≤ u) (hv : v ≤ 1) :
    Stable B n x y (.leaf i k f) l r u v := by
  rw [Margins] at h
  obtain ⟨hk,hd,hw,hf⟩ := h
  have hn := xi_pos B n
  have he := width_budget box n
  have hlr : l ≤ r := by linarith
  have huv : u < v := by linarith [(abs_le.mp hl).1,(abs_le.mp hr).2]
  have est (w z : ℝ) (hw' : w ∈ Icc l r) (hz : z ∈ Icc u v) (e : |w-z| ≤ xi B n) :=
    tilt_move (a := x ∘ f) (b := y ∘ f) box
      (abs_le.mpr ⟨hl'.trans hw'.1,hw'.2.trans hr'⟩)
      (abs_le.mpr ⟨hu.trans hz.1,hz.2.trans hv⟩) e
      (fun j => hx (f j)) (fun j => hy (f j)) hk hd (i+1)
  refine ⟨huv,?_,?_,(est l u ⟨le_rfl,hlr⟩ ⟨le_rfl,huv.le⟩ hl).1,
    (est r v ⟨hlr,le_rfl⟩ ⟨huv.le,le_rfl⟩ hr).1,?_⟩
  · rw [eval]
    apply tilt_mono (by unfold realPoly; fun_prop)
    intro z hz
    obtain ⟨w,hw',e⟩ := near hl hr hlr hz
    linarith only [(abs_le.mp (est w z hw' hz e).2).2,(hf w hw').1,slope_budget B n]
  · intro z hz
    obtain ⟨w,hw',e⟩ := near hl hr hlr hz
    have hm : |eval B n x (.leaf i k f) w - eval B n y (.leaf i k f) z| ≤ tau B n^128 :=
      (est w z hw' hz e).1
    have ht : tau B n^128 ≤ 1 := by simpa using tau_pow B n (show 0 ≤ 128 by decide)
    exact abs_le.mpr (by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hf w hw').2
      obtain ⟨h₃,h₄⟩ := abs_le.mp hm
      constructor <;> linarith only [h₁,h₂,h₃,h₄,ht])
  intro z hz hz' _
  exact (est z z hz hz' (by simpa using hn.le)).1

end Template

end Witsenhausen.Score.Search
