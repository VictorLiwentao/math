module
public import SolvedProblems.WitsenhausenPaths
public import SolvedProblems.WitsenhausenRepresentation

/-! # ProofAtlas 380 — the scalar Gaussian control problem

The existence and representation theorems are unconditional for positive
parameters. The search results require proofs of the finite-list estimates.
In particular, neither coverage nor scoring accuracy is inferred from
existence of an optimizer. Index n here denotes level n + 1 in the paper.
-/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Filter Topology Set

/-- The outstanding uniform approximation obligation for a given list.
The threshold is identified by the optimizer's law, including at jumps. -/
def CoversOptima (lam σ : ℝ) (B : ℕ) (L : Lists) (A : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ f g, Measurable f → Measurable g → cost lam σ f g = value lam σ →
    ∀ b, Monotone b → (∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) →
    Covered lam σ B L A b

variable {lam σ : ℝ} {B : ℕ} {C : ℝ} {L : Lists} {A : ℕ → ℕ → ℝ → ℝ}
    (hl : 0 < lam) (hs : 0 < σ) (h : Accurate lam σ B C L A)
    (hc : CoversOptima lam σ B L A)
include hl hs h hc

/-- Every optimal policy is recovered, up to null sets, if the paper's
finite-list estimates are established. See also Accurate.infinite for
the direction from paths to optima. -/
theorem all_optima {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ho : cost lam σ f g = value lam σ) :
    ∃ x b, (L.tree B).Infinite x ∧ Converges lam σ B (fun n => A n (x n)) b ∧
      f =ᵐ[normal] inverse b ∧ g =ᵐ[volume] bayes (inverse b) := by
  obtain ⟨b,hm,he,hd,hu⟩ := optimal_representation hl hs hf hg ho
  obtain ⟨x,hx,ha⟩ := h.converse (hc f g hf hg ho b hm hu)
  exact ⟨x,b,hx,ha,he,hd⟩

theorem search :
    ∃ (alive : ∀ n, ((L.tree B).paths n).Nonempty) (bstar : ℝ → ℝ),
      Converges lam σ B (fun n => A n (Tree.entry ((L.tree B).first alive n) n)) bstar := by
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal hl hs
  obtain ⟨b,hm,_,_,hu⟩ := optimal_representation hl hs hf.measurable hg ho
  have hb := hc _ _ hf.measurable hg ho b hm hu
  exact ⟨h.alive hb,h.selected hb⟩

end Witsenhausen
