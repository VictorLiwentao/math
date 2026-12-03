# On-manifold centers can shatter arbitrarily many points on an almost flat graph

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

In fixed intrinsic dimension four, a smooth graph can carry n points strictly shattered by ambient unit balls with centers on that same graph. The graph can be arbitrarily close to a plane in any prescribed finite derivative norm.

[Proof (PDF)](graph-centered-ball-shattering.pdf) · [LaTeX](graph-centered-ball-shattering.tex) · [Cite](citation.bib)

Original question, Gokul Bhusal, Delanna Do, Ekaterina Merkurjev, Kevin Miller and Stephan Wojtowytsch (2026), Section 3.5, question following Theorem 3.12. [Source](https://arxiv.org/abs/2611.13337)

The codimension grows with n. The metric is the ordinary ambient Euclidean distance. [Exact finite check](verify.py)

**Significance estimate 76/100.** Answers the noiseless, center-constrained question. Linear growth with codimension persists even when the data are on the unit sphere and the centers are near zero. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/GraphCenteredBallShattering.lean). Independent mathematical review and priority confirmation are pending.
