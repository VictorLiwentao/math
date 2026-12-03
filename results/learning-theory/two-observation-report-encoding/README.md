# The unrestricted multi-observation elicitation frontier collapses at two draws

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Under the unrestricted definition, a real-valued report and two independent draws suffice for every finite-alphabet property. This determines the unrestricted power-norm frontier.

[Proof (PDF)](two-observation-report-encoding.pdf) · [LaTeX](two-observation-report-encoding.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The real report encodes a distribution. A single bounded identification equation has expected value equal to squared distance from the decoded distribution. The smooth-intermediate frontier remains open.

Original question by Sebastian Casalaina-Martin, Rafael Frongillo, Tom Morgan and Bo Waggoner (2017), §5.2 norm-frontier question under Definition 5. [Original source](https://proceedings.mlr.press/v65/casalaina-martin17a.html)

**Significance estimate 58/100.** Clarifies a consequential distinction between the unrestricted and smooth definitions. The encoding is discontinuous and gives no practical reduction in the data required to learn a distribution. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/FiniteAlphabetReports.lean). Independent mathematical review and priority confirmation are pending.
