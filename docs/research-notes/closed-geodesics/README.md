# Centralizers and higher homotopy under a finite closed geodesic hypothesis

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · Research draft

[Paper](paper.pdf) · [Source](paper.tex) · [Original question and sources](target.json) · [BibTeX](citation.bib)

Does every closed connected Riemannian manifold of dimension at least two carry infinitely many geometrically distinct prime closed geodesics?

**Partial result.** Suppose the fundamental group has infinitely many conjugacy classes. Corollary 2 gives a positive answer if some higher homotopy group has nonzero invariants or coinvariants, or if one is nonzero and finitely generated as an abelian group. [Shelukhin and Zhang, Theorem A and Remark 1](https://arxiv.org/pdf/2307.13877v2#page=3) explain where the earlier argument uses a bumpy metric.

The proof marks a lift of the starting point of a loop. This replaces critical circles by lines and lets the argument track local homology under iteration. Lemmas 3–5 give the vanishing argument. Theorem 1 constrains centralizers and the action on higher homotopy. Corollary 6 uses the unit equation to show how far points of nearly minimal displacement must stray from a minimizing axis.

The argument leaves open, among others, cases with contractible universal cover and cyclic centralizers, and the possibility of an infinite fundamental group with only finitely many conjugacy classes.

## Rebuild

Run `sh build.sh` in this folder with pdfLaTeX installed. To check the files as downloaded, run `sha256sum -c SHA256SUMS` before rebuilding. The checksums verify the files only.

[Other research notes](../../../#other-research-notes)
