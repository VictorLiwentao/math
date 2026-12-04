# Which limits can information content have?

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

At every fixed variance fraction strictly between zero and one there are log-concave counterexamples to the proposed normal approximation. All nondegenerate limits on the square-root dimension scale are classified, and a Wasserstein bound gives normality at the upper endpoint.

[Proof (PDF)](information-fluctuation-limits.pdf) · [LaTeX](information-fluctuation-limits.tex) · [Cite](citation.bib)

Original question, Dongbin Li (2023), Conjecture 8, Section 3.3. [Source](https://udspace.udel.edu/items/4670511b-479e-454b-8953-b277f0af7b69)

**Significance estimate 84/100.** An exact classification replaces a conjectured universal central limit theorem. The concentration scale and sharp upper variance bound come from earlier work. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/InformationLimitClassification.lean). Independent mathematical review and priority confirmation are pending.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and proof

The CDF counterexamples have exact variance. A separate endpoint theorem gives Gaussian convergence as the variance fraction tends to one. [Read the statement](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondResearchRelease.lean#L28) · [Open the proof](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/InformationFluctuationLimits.lean#L474) · [Release and reproduction instructions](../../../docs/research-release-2.md)
