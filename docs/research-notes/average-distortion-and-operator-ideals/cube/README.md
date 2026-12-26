# Projections inside central sections of a cube

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof notes](CHECKS.md) · [Finite checks](check.py)

**Proposed answer to [Naor, Remark 105](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=96).** For every nonzero linear subspace $E\subseteq\mathbb R^n$, there is an origin-symmetric convex body $L\subset E\cap[-1,1]^n$ satisfying

$$
\max_{\substack{u\in E\\ \|u\|_2=1}}
\operatorname{vol}_{\dim E-1}(\operatorname{proj}_{E\cap u^\perp}L)
\le \tfrac52\operatorname{vol}_{\dim E}(L).
$$

This includes every half-dimensional subspace in the proposed random model. All directions use the same body in the original Euclidean coordinates.

The main idea is to restrict a product of cubic bumps to the section. A bound on its directional derivatives controls a weighted sum of perimeters. A minimax argument produces one body with the desired projection bounds. Section 3 uses the same density to prove the extension estimate in the remark by a separate trace argument.
