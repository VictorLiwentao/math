# Gaussian partitions and coarse embeddings of Lₚ above two

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · Research draft

[Paper](paper.pdf) · [Source](paper.tex) · [Original question and sources](target.json) · [BibTeX](citation.bib)

Must every real Banach space uniformly homeomorphic to Lₚ[0,1] be linearly isomorphic to it?

**Partial result.** Theorem A treats 2 < p < ∞ and allows coarse equivalence. Theorem B finds a complemented copy of Lₚ inside a closed subspace when a map separates one distance by more than twice its small-scale oscillation. The proof combines Gaussian smoothing, an entropy estimate and a construction of the Haar system. Compare [Johnson, Lindenstrauss and Schechtman, Section 8](https://arxiv.org/abs/math/9701203) and [Baudier and Lancien, Problem 22](https://arxiv.org/abs/2512.00817).

**Below two.** The [near-isometry paper](near.pdf) proves that for each 1 < p < 2 there is a distortion threshold strictly greater than one. A coarsely dense embedding of Lₚ into a Banach space below that threshold forces linear isomorphism. See Theorem B and the [source](near.tex).

**What remains.** The distortion bound is still needed. For 1 < p < 2, replacing one of k equally weighted resolutions has a cost whose sum is bounded by a constant times k^(1−p/2). That bound grows in this range. A separate note derives a weighted Hilbert space estimate and explains why conditioning on other resolutions still poses a problem.

[Main proof checks](CHECKS.md) · [Parallel chords and conditional variance below two](lower.pdf) · [Supplement source](lower.tex)

## Rebuild

Run `sh build.sh` in this folder with pdfLaTeX installed. To check the files as downloaded, run `sha256sum -c SHA256SUMS` before rebuilding. The checksums verify the files only.

[Other research notes](../../../#other-research-notes)
