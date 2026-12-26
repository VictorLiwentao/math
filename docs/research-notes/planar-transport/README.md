# Cotype and support size in planar transportation cost spaces

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [Source](paper.tex) · [BibTeX](citation.bib) · [Exact question](target.json) · [Why the proof loses scales](sharp.md)

**Scope.** The paper proposes bounds toward Bourgain’s question about the universality of planar Wasserstein space. The question permits measures with unlimited support and spread. It remains open in this approach.

## Main result

Give the n-dimensional integer grid of side 64n³ the maximum metric. Suppose it embeds into planar Wasserstein space with fixed distortion and lower distance scale a. For some positive c depending only on the distortion and all sufficiently large n, put M = exp(exp(c n)).

- Theorem 8 shows that every image must be at Wasserstein distance at least aM from every probability on at most M sites. The sites can be different for each image.
- Corollary 9 gives the same distance bound from every probability carried by a line.
- Theorem 1 and Corollary 6 bound cotype two by C√log(2 + log N) for an arbitrary N-point planar set. Corollary 10 gives a uniform estimate for snowflakes.

## Proof guide

1. Four sign rows are chosen before decomposing their flows into cycles. Lemma 3 controls overlapping dyadic parents using the maximal inequality. Lemma 4 takes a supremum over a fixed countable set of possible endpoints to handle dependence on the cycle decomposition.
2. Lemma 5 averages over one residue class of dyadic scales. The random ordering is from Fakcharoenphol, Rao and Talwar. The offset pays for the logarithmic loss in the separation estimate.
3. Theorem 7 obtains a necessary cotype bound by smoothing a multilinear interpolation. It allows nonlinear maps.
4. Theorem 8 first decomposes measures into a core and countably many local pieces with uniformly bounded distortion. The rounding that follows can be discontinuous. The integrated error is bounded separately at every grid point.

Compare [Naor, Question 7](https://arxiv.org/pdf/1809.02376v1#page=6), [Andoni, Naor and Neiman, §1.5](https://arxiv.org/pdf/1509.08677), [Haar quotients](https://arxiv.org/abs/2609.31542), [Laakso graphs](https://arxiv.org/abs/2612.21110) and [Cheng and Liu](https://arxiv.org/abs/2612.09743). These are written arguments. No claim of formal verification or priority.

## A necessary area bound

The [companion paper](area.pdf) derives an area constraint on representations of sign sums in the plane. For finite transport plans this gives a bound involving weighted crossings. Controlling crossings across scales remains open here. [Source](area.tex)

## Reproduction

Run the following commands with Python 3 and pdfLaTeX.

    sha256sum -c SHA256SUMS
    python3 check.py
    sh build.sh

The example checker enumerates all orderings, offset choices and radius intervals of positive probability for three finite line metrics. It checks the telescope and cost bound for each dipole with rational arithmetic. It does not verify the general theorem.

[Research notes](../../../#other-research-notes)
