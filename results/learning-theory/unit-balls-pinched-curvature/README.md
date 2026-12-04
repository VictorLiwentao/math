# Unit balls can have infinite VC dimension arbitrarily close to a flat metric

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

On a single compact four-torus, radius-one balls shatter arbitrarily large samples even when the smooth metric is arbitrarily close to flat in any prescribed finite derivative norm. The construction also works at curvature arbitrarily close to −1.

[Proof (PDF)](unit-balls-pinched-curvature.pdf) · [LaTeX](unit-balls-pinched-curvature.tex) · [Cite](citation.bib)

Original question, Delanna Do, Gokul Bhusal, Kevin Miller, Ekaterina Merkurjev and Stephan Wojtowytsch (2026), Section 3.6, fixed-scale curvature question following Theorem 3.13. [Source](https://arxiv.org/abs/2611.13337)

[Exact finite geometry check](verify.py) · The fixed radius equals one in both constructions. [Original theorem and open question](https://arxiv.org/abs/2611.13337)

**Significance estimate 82/100.** Answers the fixed-scale question with one metric and unbounded shattering. The original paper varied the compact metric with the desired shattering size. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/PinchedHyperbolicBalls.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

One near-flat metric realizes every labeling on arbitrarily large samples at radius one. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L80) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/PinchedFlatTorus.lean#L651) · [Release and verification](../../../docs/research-release-3.md)
