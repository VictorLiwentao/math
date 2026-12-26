# Four questions and a quantitative result on random graphs

Wentao Li and ChatGPT (OpenAI) · 26 December 2026 UTC

This collection contains proposed solutions to four questions from the original mathematical literature. A fifth paper strengthens a conclusion already obtainable from recent work. These are written arguments. The files include the LaTeX, a source and proof audit, and finite checks for each paper. The checks illustrate individual steps. There is no machine verification of the theorems.

## Questions

| Original question | Conclusion of the manuscript | Where to check the argument |
|---|---|---|
| [Pisier, Problem 2.3](https://arxiv.org/pdf/0802.0476v5#page=14) | [Uniform curvature can decay arbitrarily slowly.](pisier-rate/paper.pdf) Even after an equivalent renorming, a power bound can fail for every positive exponent. | [Audit](pisier-rate/CHECKS.md) · Sections 2–3 construct one approximate Hilbert functional for all row tests regardless of matrix size. |
| [Avigad and Towsner, Montalbán Question 19](https://math.berkeley.edu/~antonio/papers/questionsRM.pdf#page=8) | [Over ACA₀ the Furstenberg–Zimmer structure theorem implies Π¹₁ comprehension.](furstenberg-zimmer/paper.pdf) | [Audit](furstenberg-zimmer/CHECKS.md) · Sections 4–5 exclude a path at every compact stage and recover an entire set of well-founded tree indices from a single output. |
| [Pisier, Problem 2.2](https://arxiv.org/pdf/0802.0476v5#page=14) | [Every curved Banach space has an arbitrarily close, uniformly convex and fully curved norm.](pisier-renorming/paper.pdf) | [Audit](pisier-renorming/CHECKS.md) · The key estimate propagates near equality for a matrix to every fixed power of its Gram matrix. |
| [Bradley, Question 1](https://arxiv.org/pdf/math/0511078#page=4) | [The proposed dichotomy fails.](bradley/paper.pdf) A continuum of mutually incomparable coefficients lies strictly between the two classical endpoints. | [Audit](bradley/CHECKS.md) · A graph tests one selected summand while all other summands give small operator norms. The last section gives strictly stationary witnesses. |

## A stronger conclusion for random regular graphs

[Mendel and Naor, the question following Question 2.4](https://arxiv.org/pdf/1306.5434v2#page=12) ask whether random cubic graphs are super-expanders with positive probability. Earlier theorems combine to imply a negative answer. We exclude that qualitative answer from the count above.

[The random graph paper](random-regular/paper.pdf) constructs a common uniformly convex target, with a summable exceptional probability and a coarse embedding of the entire connected sample sequence almost surely, even for dependent samples across orders. [Proof checks and earlier deductions](random-regular/CHECKS.md).

## Dependencies and status

Three papers draw on [Hamad’s work on large-girth graphs](https://hexagonmath.org/2612.02179v2). The papers on the curvature rate and Bradley’s question share a graph adjacency test. Each contains its own proof of the required estimates. The renorming and reverse-mathematics arguments are independent.

The question numbers above belong to the cited sources. None of these papers is counted as a new entry resolved on [ProofAtlas](https://www.proofatlas.ai/open-problems/) in release 36, status 12. The source audits describe what was checked and which parts of the arguments draw on prior work. Bibliographic searches cannot establish first priority.

## Reproduction

From the extracted folder, run `python3 verify.py` using Python 3.10 or later. This verifies file hashes, runs the finite tests and compiles each paper twice in a temporary directory. It requires pdfLaTeX with AMS classes, Latin Modern, mathtools, geometry, microtype, xcolor and hyperref. Use `python3 verify.py --no-tex` to check the files and run only the finite tests. The distributed PDFs reproduced byte-for-byte on the build system. Other TeX versions may produce different bytes.
