# The sharp shattering rate for fixed-radius hyperbolic disks

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

For a prescribed radius R, the worst VC dimension over complete hyperbolic surfaces is of order 1 + R. Closed surfaces of uniformly positive injectivity radius already attain that order.

[Proof (PDF)](fixed-radius-hyperbolic-shattering.pdf) · [LaTeX](fixed-radius-hyperbolic-shattering.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Delanna Do, Gokul Bhusal, Kevin Miller, Ekaterina Merkurjev and Stephan Wojtowytsch (2026), Section 3.4, fixed large radii on quotients. [Source](https://arxiv.org/abs/2611.13337)

**Significance estimate 78/100.** Gives matching geometric and statistical complexity bounds across all scales. The previous variable-radius construction did not control this quantity. The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/FixedRadiusHyperbolicUpper.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Lean checks the upper bound on uniformly thick quotients and separate plane and cylinder estimates. The unrestricted surface upper bound and matching lower construction are in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L120) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/FixedRadiusHyperbolicUpper.lean#L435) · [Release and verification](../../../docs/research-release-4.md)
