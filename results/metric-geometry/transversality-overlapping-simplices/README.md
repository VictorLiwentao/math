# Generic sample simplices meet transversely in their relative interiors

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

For samples with a joint density, any distinct proper sample simplices that meet in their relative interiors have exactly the expected intersection dimension, even with shared vertices. This resolves the redundant-simplex question and yields the proposed covering by median halfspaces constrained to contain any specified active face.

[Proof (PDF)](transversality-overlapping-simplices.pdf) · [LaTeX](transversality-overlapping-simplices.tex) · [Cite](citation.bib)

Original question, Petra Laketa and Stanislav Nagy (2024), Lemma 7 and the perturbation question in Lemma 8. [Source](https://gems.karlin.mff.cuni.cz/pdf/UniqueMedian.pdf)

The dimension formula for generic column spans is due to Brakensiek, Gopi and Makam. The new step identifies which maximizing partitions are possible at a common relative-interior point. [Underlying theorem](https://arxiv.org/abs/2206.05256)

**Significance estimate 65/100.** Answers the stated incidence question using an existing theorem from coding theory, then proves the constrained median-covering lemma. A companion draft constructs a unique non-data median. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/GenericSimplexTransversality.lean). Independent mathematical review and priority confirmation are pending.
