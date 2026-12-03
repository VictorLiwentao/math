# A square Dupin floating body for a smooth compactly supported density

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

A smooth, compactly supported density has a square as its quarter-depth region. Every supporting line, even at a corner, cuts off exactly a quarter of the probability.

[Proof (PDF)](square-dupin-region.pdf) · [LaTeX](square-dupin-region.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

Four density patches surrounding the empty square reduce the cap mass to a reciprocal-ratio identity. Affine images give every parallelogram. A heavy-tailed Cauchy example already gives flat sides without compact support.

Original question by Stanislav Nagy (2019), Problem 18, strict convexity of Dupin floating bodies. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf)

**Significance estimate 59/100.** Answers the strict-convexity question in the bounded smooth setting. The elementary construction distinguishes the stronger supporting-line condition from an ordinary flat depth contour. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/SquareDupinParallelograms.lean). Independent mathematical review and priority confirmation are pending.
