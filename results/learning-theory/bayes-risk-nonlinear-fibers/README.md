# A Bayes risk determined by a forecast with nonparallel fibers

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

A two-number forecast determines its own optimal expected loss, although it cannot be an invertible relabeling of any vector of expectations.

[Proof (PDF)](bayes-risk-nonlinear-fibers.pdf) · [LaTeX](bayes-risk-nonlinear-fibers.tex) · [Cite](citation.bib)

The forecast reports a direction and a height. Its level lines change direction across the probability simplex, which is impossible for a linear statistic. Its identifiable complexity is exactly two.

Original question by Rafael Frongillo and Ian A. Kash (2018), Bayes-risk conjecture in the discussion, later §6 of the Biometrika version. [Original source](https://arxiv.org/abs/1506.07212v2)

**Significance estimate 74/100.** Disproves the proposed characterization of when a Bayes risk factors through a report. The example uses four outcomes and an explicit strictly eliciting loss. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/NonlinearBayesRisk.lean). Independent mathematical review and priority confirmation are pending.
