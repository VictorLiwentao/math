# The sharp volume threshold for extensive amenability of Schreier actions

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Finite identities](check.py)

Given any nondecreasing positive volume budget V, all transitive actions with ball growth O(V(r)) from a fixed vertex are extensively amenable exactly when the sum of r/V(r) diverges. When the series converges there is a counterexample. For doubling V it has volume comparable to V.

This answers the polynomial growth question for fixed-center growth in [Juschenko, Matte Bon, Monod and de la Salle, Question 1.11, p. 6](https://arxiv.org/pdf/1503.04977v1#page=6). The source asks whether the Schreier graph “grows polynomially” and subsequently discusses uniform subexponential growth. The convention matters. These examples grow exponentially in the supremum over centers. The uniform version, [Garban’s Conjecture 5.1](https://arxiv.org/pdf/1804.01981v4#page=23) and the full interval-exchange group question are separate problems.

## Checking the argument

* In the divergence proof the angle cutoff has finite support. The product probability gives the root probability one, and the square-root vectors change little in norm for each generator. The resulting mean has the required fineness by transitivity.
* The two simultaneous symmetry projections come from two finitely generated groups, one per parity. Individual block permutations are available in the pointwise closure, which suffices to identify the fixed subspaces. The proof never uses convergence of an almost-invariant sequence under an infinite collection of words with growing lengths. Property (T) of the two groups gives the needed uniform control.
* The key inequality (3.1) estimates the **sum** of projection losses. For an odd block, only defects among its two even neighbors can contribute. Every nonempty defect set is counted at most twice. The overlap comparison (3.2) needs only double transitivity, so no uniformity claim for the entire law on subsets of fixed size is required.
* Each new residue map has a distinct maximal ideal even for repeated primes. The elementary generators give independent actions on any prescribed finite list by the Chinese remainder theorem. The property (T) input is [Ershov–Jaikin-Zapirain, Theorem 1.1](https://arxiv.org/pdf/0809.4095v2#page=1).
* The overlap budget is controlled even when V has long flat stretches or abrupt increases. The extra sizes at dyadic indices are **increments** of V. Summing the increments costs at most the final budget. The designated incoming and outgoing points give an access path of length one per block.
* The hypotheses concern an action, not volume growth of a Cayley graph. Multiplication by a generator need not be a graph automorphism of a Schreier graph. A uniform bound across centers would prevent the indicated block expansion.

The prior-work check used the original paper, the earlier recurrent-groupoid and wobbling-group results, Garban’s formulation, and searches in arXiv, Crossref, OpenCitations, DataCite and Hexagon. No prior proof of this threshold was identified. These checks are not an assertion of priority.

Run `pdflatex paper.tex` twice using TeX Live with TikZ and Latin Modern. Run `python3 check.py` to check finite projection and variance identities exactly. The general proof is mathematical, without a Lean formalization.

Wentao Li initiated the investigation. Codex (OpenAI) developed the argument and prepared the paper. December 27, 2026.
