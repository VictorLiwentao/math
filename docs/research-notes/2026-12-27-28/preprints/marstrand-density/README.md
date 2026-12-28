# Marstrand’s density theorem for arbitrary norms in every dimension

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Previous PDF](https://github.com/VictorLiwentao/math/blob/d42960312c08123d3f7d12c4595e87b9b8f7dfce/docs/research-notes/2026-12-27-28/preprints/marstrand-density/paper.pdf) · [Original draft](../../drafts/22-marstrand-s-density-theorem-for-arbitrary-norms.md) · [Preprint index](../)

[De Lellis, Conjecture 10.9](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Delellis_note136_corrected.pdf) asks for integrality of the exponent in any finite-dimensional normed space. [Del Nin and Merlo, Theorem 1.1](https://arxiv.org/abs/2508.15400) treat the plane. The paper also obtains a flat tangent along a sequence and a density gap uniform over norms. It leaves uniqueness of tangents and rectifiability open.

## Formalization target

Theorem 1.1 includes the almost-everywhere flat tangent statement with the original density normalization. Theorem 1.2 requires a single gap for all norms and all exponents in a fixed compact set disjoint from the integers. Proposition 2.1 must apply to a closed family stable under all changes of center and scale. The norm may have faces. In Section 3 the matrix need not be symmetric.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
