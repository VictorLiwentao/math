# Attainment and a convergent formula for signed distance energy on polygon boundaries

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Every convex polygon boundary has a unique finite signed measure maximizing average Euclidean distance. It consists of edge densities and vertex atoms.

[Proof (PDF)](polygon-boundary-energy.pdf) · [LaTeX](polygon-boundary-energy.tex) · [Cite](citation.bib)

Dyadic edge grids give a series for the maximum with a geometric tail and a polygon-dependent constant. This includes the square. An elementary closed form for its value remains unknown.

Original question by Steven Finch (2026), §7, Question 9 and the attainment part of Question 8. [Original source](https://arxiv.org/abs/2611.31045)

**Significance estimate 68/100.** Proves attainment and describes the optimizer for every polygon. The value is a convergent series, with finiteness already implied by comparison with a ball. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/PolygonBoundaryAttainment.lean). Independent mathematical review and priority confirmation are pending.
