# Verification guide

## Reading the proof

Start with [the 2012 source](https://arxiv.org/pdf/1206.3774v2#page=24) and [the 2025 survey](https://arxiv.org/pdf/2512.00817v1#page=222). They ask for arbitrary coarse embeddings for 2 < p < ∞. It suffices to preclude such an embedding on the explicitly realized subspace ℓₚ(ℓ₂).

The particularly sensitive steps are the absolute value in the Walsh comparison (6), the exact distance from (9), and the order of limits in Proposition 3. In Section 5, fix the number of rows before choosing any projection. Construct the coordinatewise limits backwards, then choose actual widths forwards. The finite collection of estimates at each forward step accumulates at most η slack. At q = p the gap in the exponents is strictly positive. At p = 2 it vanishes, consistent with the Hilbert space isometry. See [the internal review](REVIEW.md) for a step-by-step audit including Theorem C.

## Literature comparison

* [Albiac and Baudier (2012), Questions 6.4 and 6.5](https://arxiv.org/pdf/1206.3774v2#page=24) distinguish strictly unequal exponents from equality. Theorem A covers all of 6.5.
* [Baudier, §2.5.2, Corollary 2.24](https://arxiv.org/abs/1210.0588v3) bounds a compression exponent by 2/q. This permits slow unbounded compression.
* [Rosendal, Definition 1 and Example 10](https://doi.org/10.5802/crmath.522) give the invariant and the equilateral construction used for optimality.
* [Baudier and Lancien (2025), Definition 1.3.7 and §9.7](https://arxiv.org/abs/2512.00817v1) state the coarse hypotheses and Problem 24. Their Theorem 9.5.1 and Corollary 9.5.3 exclude embeddings subject to a linear lower bound at large scales.
* [Das, Proposition 5.11 and Corollary 5.12](https://arxiv.org/abs/2606.30909v1) give quantitative ratio bounds when the source exponent is strictly larger than the target exponent and above two.
* [Siyuan Li, Theorem 1 and Corollary 2](https://hexagonmath.org/2612.04560v1) address a two-sided power law. This answers [Naor and Schechtman, Question 1.9](https://arxiv.org/abs/1408.5819). We claim no new solution to that question. In Problem 24 the upper and lower controls can have different growth rates.
* [Companion manuscript, Theorem B](https://github.com/VictorLiwentao/math/blob/415f0943db712f538914619116619e05c3237cab/docs/research-notes/uniform-rigidity/paper.pdf) also implies the qualitative answer. No step of the new proof depends on that theorem.

Searches included primary sources, arXiv title and abstract searches, Hexagon and bibliographic records for coarse embeddings into sequence spaces, compression, separation ratios and nonlinear rigidity. A later comparison in the [standalone edition](https://github.com/VictorLiwentao/lp-coarse-embeddings) addresses [Broadbent, Theorem 1](https://hexagonmath.org/2612.09355v1), which gives the same nonembeddability conclusion by a different argument. The comparison makes no priority claim.

## Reproduction

Use Python 3.10 or later, pdfLaTeX with the packages listed in the two TeX files, and standard Unix tools. The text comparison fallback uses pdftotext. The release was tested using Python 3.12.14 and TeX Live 2025/dev (Debian).

```sh
sha256sum -c SHA256SUMS
sh verify.sh
```

Both PDFs rebuilt byte for byte in a fresh temporary directory. Other TeX distributions can produce different bytes. The verifier compares extracted text if that happens.

The Python script exhausts characters for even widths 2 through 12 and every positive flip count up to half-width. It also checks the multiplier inequality by subset sizes on four arrays and compares the direct and Walsh calculations of an indefinite quadratic cost with exact fractions. The expected output is in checks.txt. These computations check finite instances only. The general argument is in Sections 2–5.
