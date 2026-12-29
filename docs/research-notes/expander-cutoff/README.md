# A curvature criterion for cutoff on transitive expanders

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · Research draft

[Paper](paper.pdf) · [Source](paper.md) · [Original question and sources](target.json) · [BibTeX](citation.bib)

Must the mixing time of every bounded-degree vertex-transitive expander family exhibit cutoff? [Salez, Problem 2.3](https://arxiv.org/abs/2508.21055) gives the general question.

**Partial result.** The paper follows overlapping intervals of a stationary walk. If the time at which information saturates fluctuates, the limiting mean entropy must have a definite amount of curvature on a whole interval. This gives cutoff, for example, when every subsequential limiting entropy is piecewise linear. The estimates recover the cutoff location for asymptotically Ramanujan regular graphs.

The final example is an abstract random field satisfying the path estimates. It illustrates why those estimates alone cannot exclude fluctuations for actual graph walks. The general conjecture remains open.

## Symmetry and the mixing window

The [quantitative note](window.pdf) obtains a mixing window of order at most (log N)²ᐟ³ when the transition kernel commutes with the matrices of entrywise negative log transition probabilities. This holds when an automorphism can interchange each pair of vertices. [Source](window.md)

The [commutator criterion](angular.md) also treats asymptotic symmetry. Neither argument derives the extra hypothesis from vertex transitivity alone.

## Rebuild

Run `sh build.sh` in this folder with pdfLaTeX installed. To check the files as downloaded, run `sha256sum -c SHA256SUMS` before rebuilding. The checksums verify the files only.

[Other research notes](../../../#other-research-notes)

## Typeset sources

The Markdown files preserve the working text. The archive PDFs build directly from [paper.tex](paper.tex) and [window.tex](window.tex).
