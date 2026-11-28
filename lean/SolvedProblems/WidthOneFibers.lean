module

public import SolvedProblems.ScalarChainFibers
public import Mathlib.Logic.Relation

@[expose] public section

namespace ScalarChain
noncomputable section

/-- Successive positive neuron scalings, with the previous scale divided
out of the incoming weight of the next neuron. -/
inductive ScaledLayers : ℝ → List (ℝ × ℝ) → List (ℝ × ℝ) → ℝ → Prop
  | nil (u : ℝ) : ScaledLayers u [] [] u
  | cons {u t v : ℝ} {s r : List (ℝ × ℝ)} (w b : ℝ) (ht : 0 < t)
      (later : ScaledLayers t s r v) :
      ScaledLayers u ((w,b)::s) ((t/u*w,t*b)::r) v

def Scales {d q k} (p r : Param d q k) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ ScaledLayers u p.layers r.layers v ∧
    (∀ j, r.weight j = u*p.weight j) ∧ r.firstBias = u*p.firstBias ∧
    (∀ i, r.outWeight i = p.outWeight i/v) ∧ r.outBias = p.outBias

def scalingQuotient (d q k : ℕ) : Setoid (Param d q k) := Relation.EqvGen.setoid Scales

theorem quotient_bias {d q k} {p r : Param d q k} (h : (scalingQuotient d q k).r p r) :
    p.outBias = r.outBias := by
  change Relation.EqvGen Scales p r at h
  induction h with
  | rel _ _ step => obtain ⟨_,_,_,_,_,_,_,bias⟩ := step; exact bias.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Width-one layers have no nontrivial permutations. Modulo their positive
rescalings, every realization fiber has at least the cardinality of (0,∞). -/
theorem rescaling_fibers {d q j} (p : Param d q (j+2)) (hq : 0 < q) :
    Nonempty (Set.Ioi (0:ℝ) ↪ {v : Quotient (scalingQuotient d q (j+2)) //
      ∃ x, Quotient.mk _ x = v ∧ x.eval = p.eval}) :=
  quotient_fiber p hq _ (fun _ _ => quotient_bias)

end
end ScalarChain
