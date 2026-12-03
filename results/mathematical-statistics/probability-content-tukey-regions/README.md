# Identical Tukey regions can have different probability contents

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

The same depth function can give different probabilities to its own central regions. For a pair of planar laws the ratio approaches three for the innermost regions.

[Proof (PDF)](probability-content-tukey-regions.pdf) · [LaTeX](probability-content-tukey-regions.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The two laws were constructed by Nagy. Fourier inversion gives their density ratio at zero, equal to the odd double factorial in every dimension. All mixtures retain the same depth. [Original pair](https://arxiv.org/abs/1810.09207)

Original question by Stanislav Nagy (2019), Problem 10, probability contents of depth regions. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf)

**Significance estimate 63/100.** Answers a separate identifiability question about region probabilities and rules out dimension-independent multiplicative recovery. It is a short consequence of a prior construction. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/TukeyRegionProbabilityContents.lean). Independent mathematical review and priority confirmation are pending.
