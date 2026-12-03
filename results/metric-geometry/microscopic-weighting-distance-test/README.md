# Computing microscopic weights from a singular distance matrix

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

Class-average distances give the two singular-curve weightings directly. A separate finite moment test from the distance matrix decides existence and computes each limit without any symmetry or concentration assumption.

[Proof (PDF)](microscopic-weighting-distance-test.pdf) · [LaTeX](microscopic-weighting-distance-test.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Emily Roff and Simon Willerton (2026), Examples 3.10–3.11 and Remark 3.12(2). [Source](https://arxiv.org/abs/2607.05349v2)

**Significance estimate 50/100.** Answers the direct-computation question. The authors already reported both example vectors, and the general test can take factorial time. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/MicroscopicMomentDecision.lean). Independent mathematical review and priority confirmation are pending.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)
