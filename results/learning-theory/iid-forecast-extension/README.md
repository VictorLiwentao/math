# A two-observation forecast that cannot extend to dependent pairs

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

A smooth scalar forecast is strictly elicitable and identifiable on independent pairs. No scalar identifiable forecast on all joint laws can recover it, even through an arbitrary link.

[Proof (PDF)](iid-forecast-extension.pdf) · [LaTeX](iid-forecast-extension.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The product laws force parabolic level curves. Their unique affine extensions meet at one explicit strictly positive dependent law, where two different reports would both be identified.

Original question by Sebastian Casalaina-Martin, Rafael Frongillo, Tom Morgan and Bo Waggoner (2017), Definition 5 and the extension question following Remark 6. [Original source](https://proceedings.mlr.press/v65/casalaina-martin17a.html)

**Significance estimate 78/100.** Resolves the identifiable full-joint extension question from COLT with a smooth example on three outcomes. The obstruction already appears at the level of identification. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/IndependentForecastExtension.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

One scalar identification equation on the full joint simplex cannot recover the product-law forecast through any link. Companion targets verify smoothness and strict elicitation on products. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L82) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/IndependentForecastExtension.lean#L326) · [Release and verification](../../../docs/research-release-4.md)
