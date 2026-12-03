# A sharp one-bit bound for differences of log-concave integers

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

Subtracting an independent copy of a log-concave integer-valued variable increases Shannon entropy by at most one bit. Majorization gives the bound at every Rényi order, and geometric variables approach the optimal Shannon constant.

[Proof (PDF)](discrete-entropy-of-differences.pdf) · [LaTeX](discrete-entropy-of-differences.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Jiange Li, credited by Bang-Xian Han, Guoqing Zhan, Chiyu Zhou and Zhuo-Nan Zhu (2026), Section VIII-B, equation (63). [Source](https://arxiv.org/abs/2610.15716)

**Significance estimate 83/100.** Resolves the discrete difference question for arbitrary log-concave masses through an order comparison stronger than Shannon entropy. The positive-sum question remains open in the cited source. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/IntegerDifferenceMajorization.lean). Independent mathematical review and priority confirmation are pending.
