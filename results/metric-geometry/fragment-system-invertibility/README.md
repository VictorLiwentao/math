# The fragment system is invertible up to the coordinate half-gap

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

The fragment system is invertible at every admissible radius. The authors’ formulas for the magnitude and weight measure of a union of cubes therefore hold throughout that interval.

[Proof (PDF)](fragment-system-invertibility.pdf) · [LaTeX](fragment-system-invertibility.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

A hypothetical null vector gives a signed measure with zero potential. Fourier positivity forces that measure to vanish, and restrictions to successive face interiors recover every coefficient.

Original question by Sara Kališnik and Davorin Lešnik (2026), Question 8.1. [Original source](https://arxiv.org/abs/2609.26560)

**Significance estimate 63/100.** Fully characterizes the solvability radii in an explicit recent question. The argument builds directly on the authors’ potential identity. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/CubicalFragmentSystem.lean). Independent mathematical review and priority confirmation are pending.
