# No finite dimension attains the real Grothendieck constant

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../papers/grothendieck-dimension/paper.pdf) · [Preprint index](../)

[Brunner and coauthors, page 4](https://arxiv.org/pdf/0802.0760v2#page=4) ask about strict separation for each fixed vector dimension. The gap in Theorem A is uniform in matrix size. Neither the exact constant nor consecutive strict increases are claimed. [Proof audit](../../papers/grothendieck-dimension/AUDIT.md) · [Algebra checks](../../papers/grothendieck-dimension/check.py)

## Formalization target

Theorem A needs the limiting sphere operator, the cited optimal rounding theorem, the sign split in Proposition 3.1 and the distributional argument for parallel frequencies. For Theorem B include mixed states and entanglement of formation. The finite checks do not verify the analytic arguments.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
