module
public import SolvedProblems.WitsenhausenTemplateOutput

/-! Finite enumeration of templates with shared polynomial coefficients and one linear array of cuts and constants. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

def dim (B n : ℕ) := D B n + 1 + 2*M B n

def slot (B n j : ℕ) : Fin (dim B n) :=
  ⟨j % dim B n,Nat.mod_lt _ (by unfold dim; omega)⟩

def extra (B n j : ℕ) := slot B n (D B n + 1 + j)

/-- A leaf uses one private constant or the shared power series.
A cut uses the slot directly preceding the first leaf on its right. -/
def types (B n : ℕ) : ℕ → ℕ → ℕ → List (Template (dim B n))
  | 0, _, _ => []
  | f+1, i, k =>
    if k = 1 then [.leaf i (D B n + 1) (slot B n), .leaf i 1 (fun _ => extra B n (2*i))]
    else ((List.range k).filter fun j => decide (0 < j)).flatMap fun j =>
        (types B n f i j).flatMap fun a =>
          (types B n f (i+j) (k-j)).map (Template.join (extra B n (2*(i+j)-1)) a)

def templates (B n : ℕ) :=
  (List.range (M B n)).flatMap fun k => types B n (M B n) 0 (k+1)

variable {B n i k l f : ℕ} {x y z : ℝ} {A C P : ℝ → ℝ}

theorem join_mem (hk : 0 < k) (hl : 0 < l) {a b : Template (dim B n)}
    (ha : a ∈ types B n f i k) (hb : b ∈ types B n f (i+k) l) :
    Template.join (extra B n (2*(i+k)-1)) a b ∈ types B n (f+1) i (k+l) := by
  rw [types,ite_eq_right (by omega)]
  exact List.mem_flatMap.mpr ⟨k,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true hk⟩,
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,by simpa, rfl⟩⟩⟩

theorem grid_spacing {δ : ℝ} (hd : 0 < δ) (hx : OnGrid δ x) (hy : OnGrid δ y)
    (he : x < y) : x + δ ≤ y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hh : a < b := by exact_mod_cast (lt_of_mul_lt_mul_left he hd.le)
  have hh' : (a:ℝ)+1 ≤ b := by exact_mod_cast hh
  simpa [mul_add] using mul_le_mul_of_nonneg_left hh' hd.le

theorem robust_count {δ η K : ℝ} (h : Robust P δ η K i k x y A) : 0 < k := by
  induction h with
  | single => exact Nat.one_pos
  | join _ _ _ a b => omega

theorem robust_tip {δ η K : ℝ} (hp : Continuous P) (h : Robust P δ η K i k x y A) :
    ContinuousAt A y := by
  induction h with
  | @single x y Q i _ _ _ hq _ =>
    have hc : Continuous Q := by
      rcases hq with rfl|⟨_,_,_,rfl⟩
      · exact hp
      exact continuous_const
    unfold tilt
    fun_prop
  | @join i j k x y z A C _ h _ _ ih =>
    apply ih.congr
    filter_upwards [Ioi_mem_nhds h.lt] with t ht
    simp [splice,(show y < t from ht).not_gt]

def Matches (B n i k : ℕ) (a u : ℕ → ℝ) (w : Fin (dim B n) → ℝ) :=
  (∀ j < D B n + 1, w (slot B n j) = a j) ∧
  ∀ j, 2*i ≤ j → j+1 < 2*(i+k) → w (extra B n j) = u j

def merge (i : ℕ) (u v : ℕ → ℝ) (y : ℝ) (j : ℕ) :=
  if j+1 < 2*i then u j else if j+1 = 2*i then y else v j

theorem merge_matches {u v a : ℕ → ℝ} {w : Fin (dim B n) → ℝ}
    (hk : 0 < k) (hl : 0 < l)
    (hw : Matches B n i (k+l) a (merge (i+k) u v y) w) :
    Matches B n i k a u w ∧ Matches B n (i+k) l a v w ∧
      w (extra B n (2*(i+k)-1)) = y := by
  refine ⟨⟨hw.1,fun j hj hj' => ?_⟩,⟨hw.1,fun j hj hj' => ?_⟩,?_⟩
  · rw [hw.2 j hj (by omega),merge,ite_eq_left hj']
  · rw [hw.2 j (by omega) (by omega),merge,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [hw.2 _ (by omega) (by omega),merge,ite_eq_right (by omega),ite_eq_left (by omega)]

end Witsenhausen.Score.Search
