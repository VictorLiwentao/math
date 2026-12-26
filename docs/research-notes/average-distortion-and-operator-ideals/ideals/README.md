# Hilbert embeddings of unitary ideals and radial Mazur estimates

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof notes](CHECKS.md) · [Finite checks](check.py)

Two proposed solutions from [Naor and Ren, Section 1.4](https://arxiv.org/pdf/2502.10543v3#page=16) share this paper.

**The unitary ideal conjecture, Theorem A.** Suppose $E$ has a 1-symmetric basis, quadratic smoothness and convexity of power type $p$. The unit ball of $S_E$ admits an embedding $F$ into Hilbert space satisfying

$$
c\|A-B\|_{S_E}^{p/2}\le \|F(A)-F(B)\|_2\le C\|A-B\|_{S_E}.
$$

The inverse has the requested exponent $2/p$. A coordinate deletion estimate keeps the original exponent through a change of lattice norm. A random selection of rows transfers that estimate to singular values.

**[Problem 1.18](https://arxiv.org/pdf/2502.10543v3#page=17), Theorems B and C.** For the original normalized Schatten Mazur map and $\|A\|_p\le1$, the preimage of the Hilbert ball of radius $1/(100p)$ at the image of $A$ lies in the ball centered at $A/p$ of radius $1-1/(4p)$. Section 6 proves this independently. For spaces with an unconditional basis and quadratic smoothness, Theorem C gives a family of sufficient radii depending on the geometry.
