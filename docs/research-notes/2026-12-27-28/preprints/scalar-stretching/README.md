# Global regularity and relaxation for positive periodic scalar stretching

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Previous PDF](https://github.com/VictorLiwentao/math/blob/5181d0ffef7de3cb26e88fb13cb861d404757924/docs/research-notes/2026-12-27-28/preprints/scalar-stretching/paper.pdf) · [Original draft](../../drafts/17-positive-periodic-stretching.md) · [Preprint index](../)

[Bianchini and Elgindi, Section 3.4](https://arxiv.org/abs/2407.16450) ask whether strict positivity permits a finite-time singularity on the two-torus. The paper treats the periodic equation with the negative multiplier and positive minimum. Data with zeros and the whole-space equation are outside its scope.

## Formalization target

Theorem 1.1 requires global existence, uniqueness, both uniform bounds and decay in every smooth norm to the stated geometric mean. Lemma 2.1 must use only positivity on finite intervals. The time-uniform lower bound follows from the Hessian estimate. The inductive step in Proposition 3.1 treats order two separately.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
