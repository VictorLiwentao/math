# Borel equidecomposition and the absorption of null sets

Wentao Li · First draft December 25, 2026 · Revised December 27, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Citation](citation.bib) · [Lean project](https://github.com/VictorLiwentao/borel-equidecomposition) · [Research notes](../)

Can one cut two equal-volume Borel sets into finitely many Borel pieces and rearrange them exactly, without discarding a set of measure zero? In Euclidean dimension at least three the paper proves this for bounded sets with nonempty interior. The key step repairs an almost-everywhere matching even when the exceptional sets have different cardinalities.

| Part | Scope |
| --- | --- |
| [Theorem 1.1](paper.pdf#page=1) | Exact Euclidean equidecomposition and a common finite list of motions under uniform ball bounds. [Formal statements](https://github.com/VictorLiwentao/borel-equidecomposition/blob/main/BorelEquidecomposition/AllDimensions.lean) |
| [Section 2](paper.tex#L279) | The extension from a conull matching to the whole set |
| Theorems A and B | The paper covers five actions. The sphere, affine plane, punctured plane and hyperbolic space have written proofs here. |

The [first Euclidean paper](../borel-equidecomposition/) and [five-action version](../borel-five-actions/) preserve the two earlier arguments. See [Grabowski, Máthé and Pikhurko](https://arxiv.org/pdf/1601.02958v6#page=51) for the original setting. The planar question using rigid motions alone is separate.
