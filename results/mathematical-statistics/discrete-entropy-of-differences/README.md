# A sharp one-bit bound for differences of log-concave integers

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

Subtracting an independent copy of a log-concave integer-valued variable increases Shannon entropy by at most one bit. Majorization gives the bound at every Rényi order, and geometric variables approach the optimal Shannon constant.

[Proof (PDF)](discrete-entropy-of-differences.pdf) · [LaTeX](discrete-entropy-of-differences.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Jiange Li, credited by Bang-Xian Han, Guoqing Zhan, Chiyu Zhou and Zhuo-Nan Zhu (2026), Section VIII-B, equation (63). [Source](https://arxiv.org/abs/2610.15716)

**Significance estimate 83/100.** Resolves the discrete difference question for arbitrary log-concave masses through an order comparison stronger than Shannon entropy. The positive-sum question remains open in the cited source. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/IntegerDifferenceMajorization.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

The comparison is for independent copies with a common log-concave mass on an interval of integers, including infinite intervals. [Read the statement](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondResearchRelease.lean#L58) · [Open the proof](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/IntegerDifferenceMajorization.lean#L373) · [Release and reproduction instructions](../../../docs/research-release-2.md)
