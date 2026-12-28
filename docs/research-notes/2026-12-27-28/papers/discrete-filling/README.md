# A strict lower bound for the discrete filling constant of cycles

Wentao Li and Codex (OpenAI), December 27, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](CHECKS.md) · [Exact tests](check.py) · [Original question](https://arxiv.org/pdf/2602.17859v1#page=9)

**Briggs and Wells, Question 4.2.** Must the limiting number of vertices per squared boundary length in a triangulation filling a cycle be strictly greater than $1/8$, even in the limit allowing small shortcuts?

**Yes.** Every $n$-cycle in a graph that bounds a mod-two collection of triangles and preserves boundary distances to within a lower factor $\delta$ requires at least

$$ \frac{331}{2646}(\delta n)^2-O(\delta n+1) $$

vertices. This gives $D^*\ge 1/8+1/10584$. No genus or orientability condition is used.

A projection by two integer distance coordinates forces a lattice point count. Seven functions then control how much area the same vertices can account for in other projections. Counting two narrow strips a second time produces the strict inequality.

The exact value of $D^*$ and Gromov's Riemannian filling area conjecture are separate questions. The result here answers the discrete strict-inequality question.

Run Python 3 on check.py for the finite tests. To build the paper run pdfLaTeX twice on paper.tex with the standard TeX Live packages including TikZ.
