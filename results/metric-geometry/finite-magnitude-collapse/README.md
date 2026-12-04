# Full magnitude can concentrate at a singleton in a compact convex subset of L¹

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

In one compact convex metric space, finite sets shrink to a point while their magnitudes approach the magnitude of the entire space. The point itself has magnitude one.

[Proof (PDF)](finite-magnitude-collapse.pdf) · [LaTeX](finite-magnitude-collapse.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

In an example normalized to length one, the limiting magnitude is the square root of e. At every scale the proof computes the exact limit. It also locates the failed inequality in Proposition 3.9 of the cited preprint. [Earlier compact-limit counterexample](https://arxiv.org/abs/2610.13958) · [Finite-dimensional positive theorem](https://arxiv.org/abs/2609.26560)

Original question by Sara Kališnik and Davorin Lešnik (2025), Conjecture 5.1, finite-subspace assertion. [Original source](https://arxiv.org/abs/2506.21128v2)

**Significance estimate 79/100.** Resolves the remaining finite-limit assertion and exhibits the full size of the discontinuity in a compact convex ambient space. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/FiniteMagnitudeCollapse.lean). Independent mathematical review and priority confirmation are pending.

The [finite-star construction](../finite-sample-magnitude-discontinuity/) gives a simpler counterexample to the same clause at scale one.

## Formal statement and proof

One sequence of finite subsets retains the full ambient magnitude at every positive scale. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L39) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/FiniteMagnitudeCollapse.lean#L906) · [Release and verification](../../../docs/research-release-4.md)
