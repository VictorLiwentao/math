# Sharp certificates and selection of optimal escape paths in convex forests

[Research paper](paper.pdf) · [LaTeX source](paper.tex) · [BibTeX](citation.bib) · [Verification and scope](verification.md) · [Exact-arithmetic examples](check.py)

**Wentao Li and ChatGPT (OpenAI) · December 25, 2026**

A traveler has a map but no compass and no information about the starting point. For every compact convex planar forest with interior, which path guarantees escape at the least worst-case cost?

This draft gives a proposed full answer to the [ProofAtlas Collaboration statement](https://www.proofatlas.ai/collaboration/bellmans-lost-in-a-forest-problem/). The construction is an exact limit formula. Each finite table simultaneously bounds the optimum from below and produces, once sufficiently fine, a path guaranteed to escape. The widths of the resulting cost intervals tend to zero at an explicit rate. Section 4 specifies a single converging sequence even when many paths are optimal. No finite list of possible curve shapes is assumed.

## What the proof adds

* **Quadratic error.** At each heading, two support tests cancel the transverse component of a planar score. A neighboring heading loses at most a cosine factor. For any integer m ≥ 4, an escaping path of length L gives an escaping polygon with at most 4m vertices and length at most L sec(π/m).
* **A lower bound for all competitors.** A word records witness choices for all sampled headings. For every word, a convex combination in a finite Gram matrix certifies a lower bound. Keeping the best word alone would leave this comparison incomplete. Nested choices give convergence of velocities in L² and uniform convergence of paths.
* **Structure of every optimum.** Each constant-speed optimizer is simple and its unit tangent has bounded variation. Only finitely many chords traverse the interior of the path's own convex hull, with a quantitative bound. Individual boundary portions can still be complicated.
* **A limit on computation.** There is an explicit family of analytic, positively curved forests for which one cannot uniformly approximate an exact optimal trace within even a fixed small error. The obstruction is a switch between segments and paths with minimum width at least 0.98. It answers the uniform reading of [Canel, Section 4.2](https://arxiv.org/abs/2609.31352v1).

The tables are very large. They yield effective error bounds on cost. No uniform rate of convergence to the particular limiting trace is claimed. The paper contains a written mathematical proof. The finite examples are checks of individual steps. No Lean verification or external acceptance is claimed.

## Reproduce

With pdfLaTeX, the standard LaTeX packages listed in the preamble, and Python 3.10 or later, run the following in this folder.

~~~sh
sh build.sh
~~~

For the arithmetic checks alone run the following.

~~~sh
python3 check.py
~~~

The calculations use Python's rational arithmetic. No third-party Python library, network access or shell escape in LaTeX is required. The script implements the projection for small examples, not the full exponentially large tables. See [verification.md](verification.md) for details of the scope and prior work.
