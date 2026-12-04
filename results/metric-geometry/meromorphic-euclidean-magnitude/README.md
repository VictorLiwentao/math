# Meromorphic magnitude and weighting for arbitrary compact Euclidean sets

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

Magnitude and its distribution-valued weighting extend meromorphically to the complex plane for every nonempty compact Euclidean set. Both are analytic at scale zero, so the Taylor series uniquely determines all positive-scale values.

[Proof (PDF)](meromorphic-euclidean-magnitude.pdf) · [LaTeX](meromorphic-euclidean-magnitude.tex) · [Cite](citation.bib)

Original question, Heiko Gimperlein, Magnus Goffeng and Nikoletta Louca (2022), Section 7.2 and Theorem 7.3, following Gimperlein and Goffeng (2017). [Source](https://arxiv.org/abs/2201.11363)

**Significance estimate 79/100.** Removes geometric boundary hypotheses from Euclidean continuation and gives regularity of the weighting at zero. The Fredholm framework and smooth-domain continuation are prior work. The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/MeromorphicEuclideanFinite.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Lean checks continuation and regularity at zero on finite Euclidean configurations. The compact-support Fredholm argument is in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L47) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/MeromorphicEuclideanFinite.lean#L13) · [Release and verification](../../../docs/research-release-4.md)
