module
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section

namespace DisconnectedRieszMetric

open Set

/-- A positive height profile, with its oscillation and one-sided Lipschitz
bounds quantified only on the interval of attainable distances. -/
structure Profile (h : ℝ → ℝ) (D L m : ℝ) : Prop where
  diameter_pos : 0 < D
  slope_pos : 0 < L
  minimum_pos : 0 < m
  lower : ∀ s ∈ Icc 0 D, m ≤ h s
  upper : ∀ s ∈ Icc 0 D, h s ≤ 2 * m
  monotone : MonotoneOn h (Icc 0 D)
  slope : ∀ x ∈ Icc 0 D, ∀ y ∈ Icc 0 D, x ≤ y → h y - h x ≤ L * (y - x)

noncomputable def cutoff (h : ℝ → ℝ) (L s : ℝ) := min (L * s) (h s)

private theorem monotone_cutoff {h D L m} (p : Profile h D L m) :
    MonotoneOn (cutoff h L) (Icc 0 D) := fun _ hx _ hy hxy =>
  min_le_min (mul_le_mul_of_nonneg_left hxy p.slope_pos.le) (p.monotone hx hy hxy)

private theorem lipschitz_cutoff {h D L m x y} (p : Profile h D L m)
    (hx : x ∈ Icc 0 D) (hy : y ∈ Icc 0 D) (xy : x ≤ y) :
    cutoff h L y - cutoff h L x ≤ L * (y - x) := by
  unfold cutoff
  rcases le_total (L*x) (h x) with hl | hl
  · rw [min_eq_left hl]
    linarith only [min_le_left (L*y) (h y)]
  · rw [min_eq_right hl]
    linarith only [min_le_right (L*y) (h y), p.slope x hx y hy xy]

/-- The triangle inequality survives cutting the Lipschitz profile by a
linear distance when its maximum is at most twice its minimum. -/
theorem cutoff_triangle {h D L m a b c} (p : Profile h D L m)
    (ha : a ∈ Icc 0 D) (hb : b ∈ Icc 0 D) (hc : c ∈ Icc 0 D) (triangle : c ≤ a+b) :
    cutoff h L c ≤ cutoff h L a + cutoff h L b := by
  have linear {u v : ℝ} (hu : u ∈ Icc 0 D) (hv : v ∈ Icc 0 D) (leg : L*u ≤ h u)
      (tr : c ≤ u+v) : cutoff h L c ≤ cutoff h L u + cutoff h L v := by
    rw [show cutoff h L u = L * u from min_eq_left leg]
    rcases le_total c v with cv | vc
    · linarith [monotone_cutoff p hc hv cv, mul_nonneg p.slope_pos.le hu.1]
    have s := lipschitz_cutoff p hv hc vc
    linarith [mul_le_mul_of_nonneg_left (show c-v ≤ u by linarith) p.slope_pos.le]
  by_cases al : L*a ≤ h a
  · exact linear ha hb al triangle
  by_cases bl : L*b ≤ h b
  · simpa only [add_comm (cutoff h L b)] using linear hb ha bl (by linarith)
  rw [show cutoff h L a = h a from min_eq_right (le_of_not_ge al),
    show cutoff h L b = h b from min_eq_right (le_of_not_ge bl)]
  exact (min_le_right _ _).trans (by linarith [p.upper c hc, p.lower a ha, p.lower b hb])

theorem cutoff_bounds {h D L m s} (p : Profile h D L m) (hs : s ∈ Icc 0 D) :
    min L (m / D) * s ≤ cutoff h L s ∧ cutoff h L s ≤ L * s := by
  refine ⟨le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1) ?_, min_le_left _ _⟩
  have mD := div_nonneg p.minimum_pos.le p.diameter_pos.le
  calc
    min L (m / D) * s ≤ (m / D) * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs.1
    _ ≤ (m / D) * D := mul_le_mul_of_nonneg_left hs.2 mD
    _ = m := div_mul_cancel₀ _ p.diameter_pos.ne'
    _ ≤ h s := p.lower s hs

/-- An actual metric on every bounded input space. Its distance is the
manuscript's clipped radial profile and satisfies explicit two-sided
bi-Lipschitz bounds in the original distance. -/
theorem cutoff_metric {X : Type*} [source : MetricSpace X] {h D L m} (p : Profile h D L m)
    (diameter : ∀ x y : X, dist x y ≤ D) :
    ∃ ρ : MetricSpace X, (∀ x y, ρ.dist x y = min (L * source.dist x y) (h (source.dist x y))) ∧
      0 < min L (m / D) ∧ ∀ x y, min L (m / D) * source.dist x y ≤ ρ.dist x y ∧ ρ.dist x y ≤ L * source.dist x y := by
  have mem (x y : X) : dist x y ∈ Icc 0 D := ⟨dist_nonneg, diameter x y⟩
  have lower := lt_min p.slope_pos (div_pos p.minimum_pos p.diameter_pos)
  let ρ : MetricSpace X := {
    dist := fun x y => cutoff h L (dist x y)
    dist_self := fun x => by
      rw [dist_self, cutoff, mul_zero, min_eq_left]
      exact p.minimum_pos.le.trans (p.lower 0 ⟨le_rfl,p.diameter_pos.le⟩)
    dist_comm := fun x y => congrArg (cutoff h L) (dist_comm x y)
    dist_triangle := fun x y z => cutoff_triangle p (mem x y) (mem y z) (mem x z) (dist_triangle x y z)
    eq_of_dist_eq_zero := fun {x y} eq => by
      have b := (cutoff_bounds p (mem x y)).1
      rw [eq] at b
      exact dist_le_zero.mp (nonpos_of_mul_nonpos_right b lower) }
  exact ⟨ρ, fun _ _ => rfl, lower, fun x y => cutoff_bounds p (mem x y)⟩

end DisconnectedRieszMetric
