module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Linarith

/-! Coercivity converts the two operator-error estimates into a norm bound for the
solutions of the Euler equations. The Fourier estimates providing those inputs
for Euclidean compact sets are in the manuscript. -/
@[expose] public section
namespace MicroscopicWeighting

def stability : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b d : V →ₗ[ℝ] ℝ) (v w : V) (c η ε : ℝ),
    0 < c → 0 ≤ η → 0 ≤ ε →
    (∀ h, c * ‖h‖ ^ 2 ≤ A h h) →
    (∀ h, A v h = -b h) → (∀ h, B w h = -d h) →
    (∀ h, |(B w) h - (A w) h| ≤ η * ‖w‖ * ‖h‖) →
    (∀ h, |d h - b h| ≤ ε * ‖h‖) →
    ‖v - w‖ ≤ (η * ‖w‖ + ε) / c

end MicroscopicWeighting
