# Euclidean distortion of finite subsets of Lp at growing exponents

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact tests](check.py)

**Proposed proof of [Naor and Ren, Conjecture 1.2](https://arxiv.org/pdf/2502.10543v3#page=5).** If the exponent p is at least two and grows more slowly than log n, every n-point subset of Lp embeds into a Hilbert space with distortion growing more slowly than log n.

Theorem A gives the uniform estimate

$$
 c_2^n(L_p)\le C\sqrt{(\log n)(p+\log(2+\log n))}.
$$

The core argument compares two weighted graphs on the same points. A random walk separates most pairs at the time chosen for their distance. To pay for all those times at once, the proof maps small clusters into single points on the scales where ball cardinalities barely grow. A martingale argument controls the remaining displacements.

[Siyuan Li’s fixed-exponent estimate](https://hexagonmath.org/2612.04510v1) gives a sharper power of log n when p is fixed. The issue here is how the bound depends on p as n grows.

Compile the source twice with pdfLaTeX. The Python tests use the standard library and check finite parts of the written proof. There is no Lean formalization.
