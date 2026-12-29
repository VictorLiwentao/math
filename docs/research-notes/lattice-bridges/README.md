# Two problems in probability and analysis

[Six-variable integral for the square lattice](../square-lattice-integral/) · [Simple cubic lattice](../cubic-connective-constant/)

Research drafts prepared by ChatGPT (OpenAI) for Wentao Li, December 21, 2026, Chicago time. Neither problem is counted as a full resolution. The identifiers below refer to the [December 19 ProofAtlas data](https://www.proofatlas.ai/data/open-problems/top500-v36-status-7.json). The file `targets.json` preserves the two target texts and their source links, since release ranks change.

## Square-lattice connective constant · 399

[Eight-page paper](bridge-bounds.pdf) · [LaTeX](bridge-bounds.tex)

Theorem 1.1 gives explicit two-sided bounds from one finite irreducible-bridge polynomial. The older lower bound is exactly Jensen's equation (4). The argument for the upper bound cuts each walk at parallel lines, pairs arms of a return and reserves a more expensive encoding for exceptional pieces. Pages 2–3 contain the entire self-contained proof.

Theorem 4.1 sharpens the asymptotics. Its first improvement uses Duminil-Copin and Hammond. Its second uses Theorem B of [Lu, v2](https://arxiv.org/abs/2612.12470v2), a preprint whose proof has not been independently checked here. In particular the use of this input for subpaths of a longer random walk needs justification. Equation (4.3) on page 5 controls the total entropy loss of the subpaths.

Proposition 5.1 gives an exact rational series with an explicit tail bound. It depends on progressively wider strip counts. A convergent representation alone falls short of the usual aim of identifying the exact square-lattice value. The finite-size bounds are the main claims for mathematical review. No claim of numerical improvement or priority is made.

## Erdős similarity · 494

[Two-page note](similarity.pdf) · [LaTeX](similarity.tex)

A common set of dilations of Hausdorff dimension one defeats uniform positive phase separation for each fixed multiplier in a prescribed countable family when successive ratios tend to zero. The convergence is pointwise in the multiplier. Proposition 2 gives an explicit sequence with a stronger simultaneous property for products. Neither result establishes that an affine copy survives in any particular set. They address one proposed way of adapting periodic tests to very fast decay. They do not challenge the [geometric case](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026/geometric-erdos-similarity.pdf).

## Reproduce the checks

Use a POSIX shell, Python 3.10 or later with the standard library, and for rebuilding the PDFs a TeX Live installation providing pdfLaTeX, AMS classes, Latin Modern, microtype, mathtools, geometry, TikZ and hyperref, plus pdfinfo. No external input files are needed.

```sh
sh check.sh
sh build.sh
```

* `bridges.py` uses a planar sweep and an independent depth-first walk search. The two methods agree on every coefficient through span 6 and length 15. The sweep alone produces the table through width 7, length 50. The reciprocal roots use integer comparisons and the series sums use exact fractions before decimal display.
* `cuts.py` tests both orientations and every residue at widths 2, 3 and 4 for all 5,916 eight-step walks. It checks recovery from the reflected bridge pieces, span and length bounds, the number of chunks, and the last-occurrence bound for blocks at dyadic lengths. The smaller cutoff at width 2 exercises long internal runs.
* `check.sh` compares fresh output with `counts.txt` and `cuts.txt`. Run with Python assertions enabled. Passing these tests validates finite computations only. Neither paper is a Lean formalization.
* `SHA256SUMS` records the versions distributed here. A local PDF rebuild with a different TeX version can change PDF bytes.
