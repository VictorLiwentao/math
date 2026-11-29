module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace EscapingVertex
noncomputable section
abbrev Point := ℝ × ℝ
abbrev Row := ℝ × ℝ × ℝ
abbrev Weights := Row × Row × Row × Row × Row

def eval (a : Row) (z : Point) := a.1*z.1 + a.2.1*z.2 + a.2.2
def active (z : Point) : Point := (max 0 z.1, max 0 z.2)
def first (w : Weights) (z : Point) : Point := (eval w.1 z, eval w.2.1 z)
def second (w : Weights) (z : Point) : Point :=
  (eval w.2.2.1 (active (first w z)), eval w.2.2.2.1 (active (first w z)))
def last (w : Weights) (z : Point) := eval w.2.2.2.2 (active (second w z))

/-- The two scalar preactivations have the same strict sign or both vanish. -/
def same (u v : ℝ) := (u = 0 ↔ v = 0) ∧ (0 < u ↔ 0 < v)
def signs (z z' : Point) := same z.1 z'.1 ∧ same z.2 z'.2

/-- A node is nonconstant on every preceding sign cell it meets at threshold zero. -/
def crosses (cell : Point → Point → Prop) (f : Point → ℝ) :=
  ∀ z, f z = 0 → ∃ z', cell z z' ∧ f z' ≠ 0

def transversal (w : Weights) :=
  crosses (fun _ _ => True) (fun z => (first w z).1) ∧
  crosses (fun _ _ => True) (fun z => (first w z).2) ∧
  crosses (fun z z' => signs (first w z) (first w z')) (fun z => (second w z).1) ∧
  crosses (fun z z' => signs (first w z) (first w z')) (fun z => (second w z).2) ∧
  crosses (fun z z' => signs (first w z) (first w z') ∧ signs (second w z) (second w z')) (last w)

def det (a b : Row) := a.1*b.2.1-a.2.1*b.1

/-- General position of two lines at each of the first two layers and of the final line. -/
def generic (w : Weights) := det w.1 w.2.1 ≠ 0 ∧ det w.2.2.1 w.2.2.2.1 ≠ 0 ∧
  (w.2.2.2.2.1 ≠ 0 ∨ w.2.2.2.2.2.1 ≠ 0)
def good : Set Weights := {w | generic w ∧ transversal w}

def curve (e : ℝ) : Weights :=
  ((1,0,0),(0,1,0),(1,e,-1),(0,1,1),(1,e/(1+e),-1))

theorem layer_generic (e : ℝ) : generic (curve e) := by simp [generic,curve,det]
theorem curve_first (e : ℝ) (z : Point) : first (curve e) z = z := by simp [curve,first,eval]
theorem curve_second (e : ℝ) (z : Point) : second (curve e) z =
    (max 0 z.1 + e * max 0 z.2 - 1, max 0 z.2 + 1) := by
  rw [second,curve_first]
  simp [curve,eval,active,sub_eq_add_neg]
theorem curve_last (e : ℝ) (z : Point) : last (curve e) z =
    max 0 (second (curve e) z).1 + e/(1+e)*max 0 (second (curve e) z).2 - 1 := by
  simp [last,curve,eval,active,sub_eq_add_neg]

theorem same_pos {x y : ℝ} (h : 0 < x) (k : 0 < y) : same x y := by
  simp [same,h,k,h.ne',k.ne']
theorem same_refl (x : ℝ) : same x x := by simp [same]

theorem reference : curve 0 ∈ good := by
  refine ⟨layer_generic _, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    exact ⟨(1,1),trivial,by norm_num [curve_first]⟩
  · intro z _
    exact ⟨(1,1),trivial,by norm_num [curve_first]⟩
  · intro z h
    simp only [curve_second,zero_mul,add_zero] at h
    have hx : 0 < z.1 := by by_contra! hn; rw [max_eq_left hn] at h; norm_num at h
    refine ⟨(3,z.2), ?_, ?_⟩
    · simp only [curve_first]; exact ⟨same_pos hx (by norm_num),same_refl _⟩
    · norm_num [curve_second]
  · intro z h
    simp only [curve_second] at h
    linarith [le_max_left 0 z.2]
  · intro z h
    simp only [curve_last,curve_second,zero_div,zero_mul,add_zero] at h
    have hx : 0 < z.1 := by by_contra! hn; rw [max_eq_left hn] at h; norm_num at h
    rw [max_eq_right hx.le] at h
    have hp : 0 < z.1 - 1 := by by_contra! hn; rw [max_eq_left hn] at h; norm_num at h
    refine ⟨(3,z.2), ⟨?_,?_⟩, ?_⟩
    · simp only [curve_first]; exact ⟨same_pos hx (by norm_num),same_refl _⟩
    · simp only [curve_second,zero_mul,add_zero,max_eq_right hx.le]
      exact ⟨same_pos hp (by norm_num),same_refl _⟩
    · rw [curve_last,curve_second]; norm_num

theorem perturbed {e : ℝ} (he : 0 < e) : ¬ transversal (curve e) := by
  let z : Point := (0,1/e)
  have hy : 0 < 1/e := by positivity
  have hz : second (curve e) z = (0,1/e+1) := by
    rw [curve_second]; change (max 0 0 + e * max 0 (1/e) - 1, max 0 (1/e) + 1) = _
    rw [max_self,max_eq_right hy.le]; congr 1; field_simp <;> ring
  have hl : last (curve e) z = 0 := by
    rw [curve_last,hz]
    simp only [max_self,max_eq_right (by linarith : 0 ≤ 1/e+1),zero_add]
    field_simp
    <;> nlinarith
  intro ht
  obtain ⟨z',⟨hs,htwo⟩,hne⟩ := ht.2.2.2.2 z hl
  simp only [curve_first] at hs
  have hx' : z'.1 = 0 := hs.1.1.mp rfl
  have hy' : 0 < z'.2 := hs.2.2.mp hy
  have hp' := htwo.1.1.mp (show (second (curve e) z).1 = 0 by rw [hz])
  simp [curve_second,hx',max_eq_right hy'.le] at hp'
  have heq : z'.2 = 1/e := (eq_div_iff he.ne').mpr (by nlinarith)
  have eq : z' = z := Prod.ext hx' heq
  exact hne (eq ▸ hl)

/-- The generic transversal locus in the full parameter space of widths (2,2,2,1) is not open. -/
theorem not_open : ¬ IsOpen good := by
  intro ho
  have hc : ContinuousAt curve 0 := by unfold curve; fun_prop (disch := norm_num)
  have hn := hc.preimage_mem_nhds (ho.mem_nhds reference)
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp hn
  have hh : r/2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith
  exact perturbed (by linarith : 0 < r/2) (inc hh).2

end
end EscapingVertex
