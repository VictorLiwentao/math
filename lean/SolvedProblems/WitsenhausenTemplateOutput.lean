module
public import SolvedProblems.WitsenhausenStableJoin
public import SolvedProblems.WitsenhausenExactEncoder

/-! Compile a sufficiently small parameter box and transfer the bound to the original control cost. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace Template
variable {B n m p : ℕ} {lam σ : ℝ} {x y : Fin m → ℝ} {a : Template m}

noncomputable def threshold (B n : ℕ) (x : Fin m → ℝ) (a : Template m) (t : ℝ) :=
  eval B n x a (t/radius B n)

theorem meas (B n : ℕ) (x : Fin m → ℝ) (a : Template m) :
    Measurable (threshold B n x a) := by
  have he : Measurable (eval B n x a) := by
    induction a with
    | leaf => rw [eval]; unfold tilt realPoly; fun_prop
    | join _ _ _ ha hb =>
      rw [eval]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) ha hb
  exact he.comp (by fun_prop : Measurable (fun t : ℝ => t/radius B n))

theorem unit (hr : 0 < radius B n) {t : ℝ} (ht : t ∈ window B n) :
    t/radius B n ∈ Icc (-1:ℝ) 1 := by
  constructor
  · rw [le_div_iff₀ hr,neg_one_mul]; exact ht.1
  rw [div_le_iff₀ hr,one_mul]; exact ht.2

theorem Stable.relaxed (hr : 0 < radius B n)
    (h : Stable B n x y a (-1) 1 (-1) 1) : Relaxed B n (threshold B n y a) :=
  ⟨meas B n _ _,fun _ hs _ ht e =>
    h.mono (unit hr hs) (unit hr ht) (div_le_div_of_nonneg_right e hr.le),
    fun _ ht => h.bound _ (unit hr ht)⟩

structure Feasible (B n : ℕ) (x : Fin m → ℝ) (a : Template m) : Prop where
  size : a.pieces ≤ M B n
  bounded : ∀ i, |x i| ≤ cap B n
  margins : Margins B n x a (-1) 1

variable (box : ParameterBox lam σ B)
include box

theorem Feasible.close (h : Feasible B n x a) (hy : ∀ j, |x j-y j| ≤ xi B n) :
    Stable B n x y a (-1) 1 (-1) 1 :=
  stable box h.bounded hy h.margins (by simpa using (xi_pos B n).le)
    (by simpa using (xi_pos B n).le) le_rfl le_rfl le_rfl le_rfl

theorem Feasible.relaxed (h : Feasible B n x a) : Relaxed B n (threshold B n x a) :=
  (h.close box (y := x) (fun _ => by simpa using (xi_pos B n).le)).relaxed
    (by linarith [(radius_large box (radius_bounds box n).1).1])

theorem transfer (r : Inputs lam σ B) (hp : p ≤ (n+1)^2) (h : Feasible B n x a)
    (hv : risk lam σ B n (threshold B n x a) ≤ (value lam σ).toReal + 4*tau B n^16)
    {q : Fin m → ℚ} (hq : ∀ j, |x j - q j| ≤ xi B n) :
    let out := compile B n q a
    out.Ordered (-radius B n) (radius B n) ∧ Relaxed B n out.read ∧
    cost lam σ (encode (radius B n) out.read) (finiteDecoder B n (r.c n) out.read) ≤
      value lam σ + ENNReal.ofReal ((1/2:ℝ)^p) := by
  let y := fun j => (q j : ℝ)
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  have he := h.close box (y := y) hq
  have ho : (compile B n q a).Ordered (-radius B n) (radius B n) := by
    simpa using compile_ordered (q := q) hr he.ordered
  have eq : (compile B n q a).read = threshold B n y a := funext (compile_eq hr q a)
  have hs : Relaxed B n (compile B n q a).read := eq.symm ▸ he.relaxed hr
  refine ⟨ho,hs,?_⟩
  have hk := (show (a.cuts x).length ≤ a.pieces by rw [←count x a]; omega).trans h.size
  apply rounded_pair box r hp (h.relaxed box) hs hv
    (fun i => radius B n*(a.cuts x).get i) hk
  intro t ht hh
  rw [eq,abs_sub_comm]
  apply he.off _ (unit hr ht) (unit hr ht)
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [←abs_of_pos hr,←abs_mul,abs_of_pos hr,mul_sub,mul_div_cancel₀ _ hr.ne']
  exact hh i

end Template

end Witsenhausen.Score.Search
