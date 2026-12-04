# A unique Tukey median outside the sample

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

Fifteen observations in four dimensions can have a unique halfspace median that is none of the observations. This happens with positive probability under independent standard Gaussian sampling. The construction extends to every even dimension from four onward.

[Proof (PDF)](unique-tukey-median-off-sample.pdf) · [LaTeX](unique-tukey-median-off-sample.tex) · [Cite](citation.bib)

Original question, Dušan Pokorný, Petra Laketa and Stanislav Nagy (2022), Section 3, closing question; GeMS Problem 24. [Source](https://arxiv.org/abs/2209.11445)

The source distinguishes a unique median from a median segment. The later problem list asks explicitly about random samples. [GeMS Problem 24](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems_update.pdf) · [Exact certificate](verify.py)

**Significance estimate 81/100.** Disproves the proposed convex-hull description of lower-dimensional sample medians and answers the associated existence question under smooth sampling. An exact rational certificate accompanies the proof. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/EvenDimensionalTukeyMedians.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

An open set of fifteen-point samples in four dimensions has positive Gaussian probability and a unique off-sample median. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L64) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/EvenDimensionalTukeyMedians.lean#L714) · [Release and verification](../../../docs/research-release-3.md)
