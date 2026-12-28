# Linear embeddings of Lipschitz-free spaces determine Euclidean dimension

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Previous PDF](https://github.com/VictorLiwentao/math/blob/6715432ea385b6f400c3dc1a6ac210830a69548e/docs/research-notes/2026-12-27-28/preprints/free-space-dimension/paper.pdf) · [Original draft](../../drafts/34-linear-embeddings-detect-dimension.md) · [Preprint index](../)

[Aliaga’s first survey, §3.2](https://arxiv.org/abs/2606.02918) and [second survey, §1](https://arxiv.org/abs/2612.39652) ask whether different Euclidean dimensions give isomorphic free spaces. Theorem 1.1 addresses arbitrary bounded linear embeddings and includes the [earlier complemented case](../../drafts/35-dimension-as-an-isomorphic-invariant.md). Abstract isomorphisms of the dual Lipschitz spaces and the integer-lattice questions are separate.

## Formalization target

Prove both limits of Theorem 1.2 with one exceptional set of directions per operator, independent of the smooth nonnegative test function. Lemma 2.1 controls only the first marginal. Lemma 3.1 requires a uniform limit over all normalized smooth inputs. Section 4 uses finite measurable partitions to avoid a lower bound on the angle to the column space.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
