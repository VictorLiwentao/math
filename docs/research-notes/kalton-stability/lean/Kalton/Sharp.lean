module

public import Kalton.Example

/-! # Sharpness on a unit ball

The two sequences use disjoint coordinates of a single copy of real ℓ².
For one order of limits all large distances are at least 3/2, and for
the other all large distances are at most 1/2. This already forces
distortion three.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace ENNReal

namespace Kalton

namespace Sharp

def unit (k : ℕ) : H := lp.single 2 k (1 : ℝ)

@[simp] lemma unit_norm (k : ℕ) : ‖unit k‖ = 1 := by
  unfold unit
  rw [lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2), norm_one]

lemma unit_val (k n : ℕ) : unit k n = if n = k then 1 else 0 := by
  simp [unit, lp.single_apply, Pi.single_apply]

def s (i : ℕ) := unit (2*i+1) - unit 0
def t (j : ℕ) := unit (2*j+2)

lemma s_norm (i : ℕ) : ‖s i‖ ≤ 2 := by
  unfold s
  exact (norm_sub_le _ _).trans (by simp; norm_num)

lemma t_norm (j : ℕ) : ‖t j‖ = 1 := unit_norm _

lemma s_score (i k l : ℕ) : score (s i) (k,l) =
    if k < l then (if k = i then 3 else -3) else 0 := by
  have h1 : 2*l+2 ≠ 2*i+1 := by omega
  have h2 : 2*k+1 = 2*i+1 ↔ k = i := by omega
  simp only [s, score, lp.coeFn_sub, Pi.sub_apply, unit_val, h2, ite_eq_right h1,
    ite_eq_right (show 0 ≠ 2*i+1 by omega), ite_eq_right (show 2*k+1 ≠ 0 by omega),
    ite_eq_right (show 2*l+2 ≠ 0 by omega)]
  split_ifs <;> norm_num

lemma t_score (j k l : ℕ) : score (t j) (k,l) =
    if k < l then (if l = j then -6 else 0) else 0 := by
  have h1 : 2*k+1 ≠ 2*j+2 := by omega
  have h2 : 2*l+2 = 2*j+2 ↔ l = j := by omega
  simp only [t, score, unit_val, h2, ite_eq_right h1, ite_eq_right (show 0 ≠ 2*j+2 by omega)]
  split_ifs <;> norm_num

lemma s_iso (i : ℕ) : ‖iso (s i)‖ ≤ 6 := by
  apply norm_le ((s_norm i).trans (by norm_num))
  rintro ⟨k,l⟩
  rw [s_score]
  split_ifs <;> norm_num

lemma t_iso (j : ℕ) : ‖iso (t j)‖ ≤ 6 := by
  apply norm_le ((t_norm j).trans_le (by norm_num))
  rintro ⟨k,l⟩
  rw [t_score]
  split_ifs <;> norm_num

lemma diff_score (i j k l : ℕ) :
    score (s i - t j) (k,l) = score (s i) (k,l) - score (t j) (k,l) := by
  change testMap (s i - t j) (k,l) = testMap (s i) (k,l) - testMap (t j) (k,l)
  rw [map_sub, lp.coeFn_sub]
  rfl

lemma far {i j : ℕ} (h : i < j) : 9 ≤ ‖iso (s i - t j)‖ := by
  have ht := le_norm (s i - t j) (i,j)
  rw [diff_score, s_score, t_score, ite_eq_left h, ite_eq_left h, ite_eq_left (rfl : i=i),
    ite_eq_left (rfl : j=j)] at ht
  exact le_trans (by norm_num : (9:ℝ) ≤ |3 - (-6)|) ht

lemma near {i j : ℕ} (h : j ≤ i) : ‖iso (s i - t j)‖ ≤ 3 := by
  apply norm_le ((norm_sub_le _ _).trans (by linarith [s_norm i, t_norm j]))
  rintro ⟨k,l⟩
  rw [diff_score, s_score, t_score]
  split_ifs <;> first | omega | norm_num

abbrev Ball := ↥(Metric.closedBall (0 : Space) 1)

def point (x : H) (h : ‖iso x‖ ≤ 6) : Ball :=
  ⟨(1/6 : ℝ) • (iso x), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith⟩

def left (i : ℕ) := point (s i) (s_iso i)
def right (j : ℕ) := point (t j) (t_iso j)

lemma cross_dist (i j : ℕ) : dist (left i) (right j) = (1/6 : ℝ) * ‖iso (s i - t j)‖ := by
  change dist ((1/6 : ℝ) • iso (s i)) ((1/6 : ℝ) • iso (t j)) = _
  rw [dist_eq_norm, ← smul_sub (1/6 : ℝ) (iso (s i)) (iso (t j)), ← map_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]

lemma ball_dist (x y : Ball) : dist x y ≤ 2 := by
  have hx := Metric.mem_closedBall.mp x.property
  have hy := Metric.mem_closedBall.mp y.property
  change dist x.val y.val ≤ 2
  linarith [dist_triangle x.val 0 y.val, dist_comm y.val 0]

theorem obstruction {Y : Type*} [MetricSpace Y] (hs : Stable Y) (f : Ball → Y)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x y, c * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y) :
    3 * c ≤ C := by
  let U := hyperfilter ℕ
  have hU : U.toFilter ≤ atTop := Nat.hyperfilter_le_atTop
  have bound (x y : Ball) : dist (f x) (f y) ≤ C * 2 :=
    (h x y).2.trans (mul_le_mul_of_nonneg_left (ball_dist x y) hC.le)
  have hb (g : ℕ → Ball) : Bornology.IsBounded (Set.range (fun i => f (g i))) :=
    Metric.isBounded_range_iff.mpr ⟨C*2, fun _ _ => bound _ _⟩
  let D := fun i j => dist (f (left i)) (f (right j))
  have hl (i : ℕ) : Bnd (D i) := bnd_between (fun _ => dist_nonneg) (fun _ => bound _ _)
  have hr (j : ℕ) : Bnd (fun i => D i j) :=
    bnd_between (fun _ => dist_nonneg) (fun _ => bound _ _)
  have hL : Bnd (fun i => ul U (D i)) := by
    have he (i : ℕ) := ul_mem U (f := D i) (fun _ => dist_nonneg) (fun _ => bound _ _)
    exact bnd_between (fun i => (he i).1) (fun i => (he i).2)
  have hR : Bnd (fun j => ul U (fun i => D i j)) := by
    have he (j : ℕ) := ul_mem U (f := fun i => D i j)
      (fun _ => dist_nonneg) (fun _ => bound _ _)
    exact bnd_between (fun j => (he j).1) (fun j => (he j).2)
  have H₁ : c * (3/2) ≤ ul U (fun i => ul U (D i)) := by
    apply ge_of_tendsto (ulim U hL)
    apply Eventually.of_forall
    intro i
    apply ge_of_tendsto (ulim U (hl i))
    filter_upwards [(eventually_gt_atTop i).filter_mono hU] with j hj
    apply le_trans _ (h (left i) (right j)).1
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [cross_dist]
    linarith [far hj]
  have H₂ : ul U (fun j => ul U (fun i => D i j)) ≤ C * (1/2) := by
    apply le_of_tendsto (ulim U hR)
    apply Eventually.of_forall
    intro j
    apply le_of_tendsto (ulim U (hr j))
    filter_upwards [(eventually_ge_atTop j).filter_mono hU] with i hi
    apply le_trans (h (left i) (right j)).2
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [cross_dist]
    linarith [near hi]
  have he : ul U (fun i => ul U (D i)) = ul U (fun j => ul U (fun i => D i j)) :=
    hs _ _ (hb left) (hb right) U U
  linarith

end Sharp

universe v

/-- Sharpness in Theorem A, with the Hilbert space given as the space
of square-summable real sequences on the naturals. -/
theorem optimal :
    ∃ (X : Type) (_n : NormedAddCommGroup X) (_v : NormedSpace ℝ X),
      CompleteSpace X ∧ SeparableSpace X ∧
      Function.Surjective (inclusionInDoubleDual ℝ X) ∧
      Nonempty (Sharp.H ≃L[ℝ] X) ∧
      ∀ (Y : Type v) (_m : MetricSpace Y), Stable Y →
        ∀ (f : Metric.closedBall (0 : X) 1 → Y) (c C : ℝ), 0 < c → 0 < C →
        (∀ x y, c * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y) →
        3 * c ≤ C :=
  ⟨Sharp.Space, inferInstance, inferInstance, Sharp.complete_space, Sharp.sep_space,
    Sharp.ref_space, ⟨Sharp.iso⟩, fun _ _ hs f _ _ => Sharp.obstruction hs f⟩

end Kalton
