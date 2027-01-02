import DMM.AnalyticBedford
import DMM.AnalyticFirst

/-! Local current tests for the two inequalities in the rank calculation.
A nonzero first power is detected on a holomorphic disk. The second
power is tested on every two-dimensional holomorphic parametrization,
with arbitrary motion in the parameter. -/
noncomputable section
namespace DMM.BT
open Complex Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian

/-- A disk with nonvanishing distributional Laplacian in every
neighborhood of its center, in the indicated fiber. -/
def detectsFirst (s : ℂ) : Prop :=
  ∃ (u : ℂ) (p : ℂ → Point ℂ) (U : Set ℂ), IsOpen U ∧ u ∈ U ∧
    (∀ z ∈ U, DiffLift p z ∧ vector (p z) ≠ 0 ∧ onCurve s (p z)) ∧
    ∀ V ∈ 𝓝 u, ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∩ V ∧ (∫ z, greenValue (s,toLift (p z)) * Δ φ z) ≠ 0

/-- The local square vanishes in the distributional sense. In particular
the existence of order-zero coefficients is part of this predicate. -/
def zeroSecond (S : Set ℂ) : Prop :=
  ∀ (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch),
    (∀ᶠ y in 𝓝 x, t y ∈ S ∧ onCurve (t y) (p y)) → vector (p x) ≠ 0 →
    ContDiffAt ℂ 2 t x → ContDiffAt ℂ 2 (fun y => vector (p y)) x →
    ∃ U K : Set Patch, IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ U ⊆ K ∧
      onK K (green t p) ∧ (∃ T, HessianCurrent (green t p) K U T) ∧
      ∀ T, HessianCurrent (green t p) K U T →
      ∀ φ : Patch → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        square T (green t p) (Complex.ofReal ∘ φ) firstVec secondVec = 0

theorem local_rank_tests {S : Set ℂ} (h : ∀ s ∈ S, BaseFree s) :
    (∀ s ∈ S, detectsFirst s) ∧ zeroSecond S := by
  constructor
  · intro s hs
    obtain ⟨u,p,U,_,ho,hu,hp,ht⟩ := residual_distributional_test (h s hs)
    exact ⟨u,p,U,ho,hu,fun z hz =>
      ⟨(hp z hz).1,(hp z hz).2.1,(hp z hz).2.2.1⟩,ht⟩
  · intro t p x hl hn ht hp
    have hd := differentiableAt_pi.mp (hp.differentiableAt (by decide))
    have lift : DiffLift p x := ⟨hd 0,hd 1,hd 2,hd 3⟩
    exact local_green_square
      ⟨h _ hl.self_of_nhds.1,hn,hl.mono (fun _ hy => hy.2),ht.differentiableAt (by decide),lift⟩ ht hp
end DMM.BT
