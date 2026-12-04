# The sharp norm range for Ball bodies of convex measures

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

An even convex-measure density on a strip makes the radial integral finite in every direction while its gauge fails the triangle inequality. Counterexamples with every positive radial moment finite exist at every exponent above the known norm range, including the proposed volume case.

[Proof (PDF)](sharp-ball-body-range.pdf) · [LaTeX](sharp-ball-body-range.tex) · [Cite](citation.bib)

Original question, Sergey G. Bobkov (2009), Section 2, following equation (2.5); published online 2009, journal issue 2010. [Source](https://www-users.cse.umn.edu/~bobko001/papers/2010_PTRF_Norms.pdf)

Bobkov’s positive theorem supplies the complementary range. The question about Dupin floating bodies in his Section 6 remains separate. [Rational certificate](verify.py) · [Recent work on log-concave Ball bodies](https://arxiv.org/abs/2603.14134)

**Significance estimate 79/100.** Identifies the exact universal exponent threshold even for densities with finite radial moments of every positive order and resolves the volume case raised explicitly by Bobkov. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/SharpBallBodyRange.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Lean constructs even convex-measure counterexamples above the threshold, including the volume exponent, and verifies finiteness of the positive radial moments. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L71) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/SharpBallBodyRange.lean#L46) · [Release and verification](../../../docs/research-release-4.md)
