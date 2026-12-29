# Identification in hierarchical causal models

[Countable proof rules](countable-rules/) · [Fixed seven-node graph](../packing-and-sequences/identification.pdf) · [Notes on the models](../packing-and-sequences/AUDIT.md)

Wentao Li and ChatGPT (OpenAI) · December 25, 2026

Can two models agree on all observations and still predict different effects of an intervention? These drafts study when that question admits a terminating test.

| Paper | Result | Files |
| --- | --- | --- |
| [Finite witnesses](finite-witnesses/) | For finite alphabets and the stated observation and positivity conditions, the graph gives a bound on the size of a witness to disagreement. | [PDF](finite-witnesses/paper.pdf) · [Source](finite-witnesses/paper.tex) · [Checks](finite-witnesses/check.py) |
| [A single policy parameter](single-parameter/) | On a fixed graph with countably many groups, changing one coin bias can make identification of a fixed within-unit equality event undecidable. | [PDF](single-parameter/paper.pdf) · [Source](single-parameter/paper.tex) · [Checks](single-parameter/check.py) |

**Scope.** The finite procedure requires that the subunit parents of observed subunits are themselves observed, with certain exceptions in Section 6. The second paper asks what fraction of units have identical success probabilities across all groups. For the full group–response law on that same graph, Corollary 2.2 gives a simple criterion.

[Weinstein and Blei, Discussion, p. 36](https://www.jmlr.org/papers/volume27/25-0899/25-0899.pdf#page=36) pose the general question. [Sun, Sections 3–6](https://hexagonmath.org/2612.07836v1) gives a countable identification rule and studies the limits of decision procedures. Both drafts are partial results toward the general problem.

[Research notes](../../../#other-research-notes)
