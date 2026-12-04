# Shortest prediction intervals admit no strictly consistent score on finite Gaussian mixtures

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Even when the shortest interval covering a target probability is unique, no scoring rule with finite expectations can reward it uniquely across finite Gaussian mixtures.

[Proof (PDF)](shortest-interval-positive-scores.pdf) · [LaTeX](shortest-interval-positive-scores.tex) · [Cite](citation.bib)

Earlier counterexamples used densities with gaps. The proof holds the proposed optimal interval fixed while approximating each comparison law by finite Gaussian mixtures. It permits arbitrary measurable scores.

Original question by Jonas Brehmer and Tilmann Gneiting (2020), question after Theorem 3.8. [Original source](https://arxiv.org/abs/2007.05709)

**Significance estimate 83/100.** Resolves an explicit question about a common forecasting model without imposing differentiability on the score. It concerns a specific interval forecast. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/FiniteGaussianIntervalScores.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

The theorem fixes the covered mass, permits arbitrary report dependence of the loss, and requires finite expected scores. [Read the statement](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondResearchRelease.lean#L103) · [Open the proof](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/FiniteGaussianIntervalScores.lean#L2039) · [Release and reproduction instructions](../../../docs/research-release-2.md)
