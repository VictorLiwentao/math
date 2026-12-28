# No finite dimension attains the real Grothendieck constant

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](AUDIT.md) · [Exact checks](check.py)

**Theorem A.** For every finite positive integer d, K_G(d) < K_G. The gap is uniform in the number of settings on both sides of the correlation inequality.

**Theorem B.** For every sequence of finite-dimensional bipartite strategies approaching the universal ratio, entanglement of formation tends to infinity. For pure strategies the largest squared Schmidt coefficient tends to zero. This applies even when the games vary arbitrarily.

## Which question is answered?

Brunner, Pironio, Acín, Gisin, Méthot and Scarani, [Testing the dimension of Hilbert spaces](https://arxiv.org/pdf/0802.0760v2#page=4), page 4, raised the strict inequality for **any finite N**. The existence of binary-outcome dimension witnesses was settled by other means by [Briët, Buhrman and Toner](https://arxiv.org/abs/0901.2009). [Ganz](https://hexagonmath.org/pdf/2612.09267v1#page=2) distinguished bounded vector dimension from bounded support degree in December 2026.

This paper addresses the finite-order gap. The exact numerical value of the unrestricted constant and strict growth at every consecutive pair of orders are separate questions.

## Reproduce

Run `pdflatex -halt-on-error paper.tex` twice. All references are in the source. Run `python3 check.py` for supplementary algebra tests. The analytic proof is written in the paper. It has no Lean formalization in this package.

Wentao Li initiated the research. Codex (OpenAI) developed the argument and prepared the manuscript. December 27, 2026.
